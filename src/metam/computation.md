# Computation

Computation is a core concept of dependent type theory. The terms `2`, `Nat.succ
1` and `1 + 1` are all "the same" in the sense that they compute the same value.
We call them *definitionally equal*. The problem with this, from a
metaprogramming perspective, is that definitionally equal terms may be
represented by entirely different expressions, but our users would usually
expect that a tactic which works for `2` also works for `1 + 1`. So when we
write our tactics, we must do additional work to ensure that definitionally
equal terms are treated similarly.

## Full Normalisation

The simplest thing we can do with computation is to bring a term into normal
form. With some exceptions for numeric types, the normal form of a term `t` of
type `T` is a sequence of applications of `T`'s constructors. E.g. the normal
form of a list is a sequence of applications of `List.cons` and `List.nil`.

The function that normalises a term (i.e. brings it into normal form) is
`Lean.Meta.reduce` with type signature

```lean
reduce (e : Expr) (explicitOnly skipTypes skipProofs := true) : MetaM Expr
```

We can use it like this:

```lean
def someNumber : Nat := (· + 2) $ 3

/- info: Lean.Expr.const `someNumber [] -/
#eval Expr.const ``someNumber []

/- info: Lean.Expr.lit (Lean.Literal.natVal 5) -/
#eval reduce (Expr.const ``someNumber [])
```

Incidentally, this shows that the normal form of a term of type `Nat` is not
always an application of the constructors of `Nat`; it can also be a literal.
Also note that `#eval` can be used not only to evaluate a term, but also to
execute a `MetaM` program.

The optional arguments of `reduce` allow us to skip certain parts of an
expression. E.g. `reduce e (explicitOnly := true)` does not normalise any
implicit arguments in the expression `e`. This yields better performance: since
normal forms can be very big, it may be a good idea to skip parts of an
expression that the user is not going to see anyway.

The `#reduce` command is essentially an application of `reduce`:

```lean
/- info: 5 -/
#reduce someNumber
```

## Transparency

An ugly but important detail of Lean 4 metaprogramming is that any given
expression does not have a single normal form. Rather, it has a normal form up
to a given *transparency*.

A transparency is a value of `Lean.Meta.TransparencyMode`, an enumeration with six values:
`none`, `reducible`, `instances`, `implicit`, `default` and `all`.

```lean
/-
info: inductive Lean.Meta.TransparencyMode : Type
number of parameters: 0
constructors:
Lean.Meta.TransparencyMode.all : TransparencyMode
Lean.Meta.TransparencyMode.default : TransparencyMode
Lean.Meta.TransparencyMode.reducible : TransparencyMode
Lean.Meta.TransparencyMode.instances : TransparencyMode
Lean.Meta.TransparencyMode.none : TransparencyMode
Lean.Meta.TransparencyMode.implicit : TransparencyMode
-/
#print TransparencyMode
```

Any `MetaM` computation has access to an ambient `TransparencyMode` which can be
obtained with `Lean.Meta.getTransparency`.

The current transparency determines which constants get unfolded during
normalisation, e.g. by `reduce`. (To unfold a constant means to replace it with
its definition.) The six settings form the following hierarchy:

```
none < reducible < instances < implicit < default < all
```

Each setting unfolds everything unfolded by the preceding settings, as well as:

- `none`: do not unfold constants.
- `reducible`: unfold constants tagged with the `@[reducible]` attribute.
  Note that `abbrev` is a shorthand for `@[reducible] def`.
- `instances`: additionally unfold constants tagged with
  `@[instance_reducible]`. The `instance` command applies this reducibility
  status automatically to type class instances.
- `implicit`: additionally unfold constants tagged with
  `@[implicit_reducible]`. This mode is used when checking implicit and
  instance-implicit arguments.
- `default`: unfold all constants except those tagged as `@[irreducible]`.
- `all`: unfold all constants, even those tagged as `@[irreducible]`.

The ambient transparency is usually `default`. To execute an operation with a
specific transparency, use `Lean.Meta.withTransparency`. There are also
shorthands for specific transparencies, e.g. `Lean.Meta.withReducible`.

Putting everything together for an example (where we use `Lean.Meta.ppExpr` to
pretty-print an expression):

```lean
def traceConstWithTransparency (md : TransparencyMode) (c : Name) :
    MetaM Format := do
  ppExpr (← withTransparency md $ reduce (.const c []))

@[irreducible] def irreducibleDef : Nat := 1
def defaultDef : Nat := irreducibleDef + 1
abbrev reducibleDef : Nat := defaultDef + 1
```

We start with `reducible` transparency, which only unfolds `reducibleDef`:

```lean
/- info: defaultDef + 1 -/
#eval traceConstWithTransparency .reducible ``reducibleDef
```

If we repeat the above command but let Lean print implicit arguments as well,
we can see that the `+` notation amounts to an application of the `hAdd`
function, which is a member of the `HAdd` typeclass:

```lean
set_option pp.explicit true in

/-
info: @HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) defaultDef (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))
-/
#eval traceConstWithTransparency .reducible ``reducibleDef
```

With `instances` transparency, Lean unfolds the type-class plumbing behind `+`.
Moreover, `Nat.add` is itself tagged with `@[instance_reducible]`, so it is unfolded as well:

```lean
set_option pp.fieldNotation false in

/- info: Nat.succ defaultDef -/
#eval traceConstWithTransparency .instances ``reducibleDef

-- Note: `Nat.add` is tagged with `[instance_reducible]`
/-
info: @[instance_reducible] protected def Nat.add : Nat → Nat → Nat :=
fun x x_1 => Nat.brecOn (motive := fun x => Nat → Nat) x_1 Nat.add._f x
-/
#print Nat.add
```

With `default` transparency, the unannotated definition `defaultDef` is also unfolded.
The definition `irreducibleDef` remains opaque:

```lean
set_option pp.fieldNotation false in

/- info: Nat.succ (Nat.succ irreducibleDef) -/
#eval traceConstWithTransparency .default ``reducibleDef
```

And with `TransparencyMode.all`, we're finally able to unfold `irreducibleDef`:

```lean
/- info: 3 -/
#eval traceConstWithTransparency .all ``reducibleDef
```

The `#eval` commands illustrate that the same term, `reducibleDef`, can have
different normal form for each transparency.

Why all this ceremony? Essentially for performance: if we allowed normalisation
to always unfold every constant, operations such as type class search would
become prohibitively expensive. The tradeoff is that we must choose the
appropriate transparency for each operation that involves normalisation.


## Weak Head Normalisation

Transparency addresses some of the performance issues with normalisation. But
even more important is to recognise that for many purposes, we don't need to
fully normalise terms at all. Suppose we are building a tactic that
automatically splits hypotheses of the type `P ∧ Q`. We might want this tactic
to recognise a hypothesis `h : X` if `X` reduces to `P ∧ Q`. But if `P`
additionally reduces to `Y ∨ Z`, the specific `Y` and `Z` do not concern us.
Reducing `P` would be unnecessary work.

This situation is so common that the fully normalising `reduce` is in fact
rarely used. Instead, the normalisation workhorse of Lean is `whnf`, which
reduces an expression to *weak head normal form* (WHNF).

Roughly speaking, an expression `e` is in weak-head normal form when it has the
form

```text
e = f x₁ ... xₙ   (n ≥ 0)
```

and `f` cannot be reduced (at the current transparency). To conveniently check
the WHNF of an expression, we define a function `whnf'`, using some functions
that will be discussed in the Elaboration chapter.

```lean
open Lean.Elab.Term in
def whnf' (e : TermElabM Syntax) : TermElabM Format := do
  let e ← elabTermAndSynthesize (← e) none
  ppExpr (← whnf e)
```

Now, here are some examples of expressions in WHNF.

Constructor applications are in WHNF (with some exceptions for numeric types):

```lean
/- info: [1] -/
#eval whnf' `(List.cons 1 [])
```

The *arguments* of an application in WHNF may or may not be in WHNF themselves:

```lean
/- info: [1 + 1] -/
#eval whnf' `(List.cons (1 + 1) [])
```

Applications of constants are in WHNF if the current transparency does not
allow us to unfold the constants:

```lean
set_option pp.fieldNotation false in

/- info: List.append [1] [2] -/
#eval withTransparency .reducible $ whnf' `(List.append [1] [2])
```

Lambdas are in WHNF:

```lean
/- info: fun x => x -/
#eval whnf' `(fun x : Nat => x)
```

Foralls are in WHNF:

```lean
/- info: ∀ (x : Nat), x > 0 -/
#eval whnf' `(∀ x, x > 0)
```

Sorts are in WHNF:

```lean
/- info: Type 3 -/
#eval whnf' `(Type 3)
```

Literals are in WHNF:

```lean
/- info: 15 -/
#eval whnf' `((15 : Nat))
```

Here are some more expressions in WHNF which are a bit tricky to test:

```lean
?x 0 1  -- Assuming the metavariable `?x` is unassigned, it is in WHNF.
h 0 1   -- Assuming `h` is a local hypothesis, it is in WHNF.
```

On the flipside, here are some expressions that are not in WHNF.

Applications of constants are not in WHNF if the current transparency allows us
to unfold the constants:

```lean
set_option pp.fieldNotation false in

/- info: fun x => 1 :: List.append [] x -/
#eval whnf' `(List.append [1])
```

Applications of lambdas are not in WHNF:

```lean
/- info: fun y => 1 + y -/
#eval whnf' `((fun x y : Nat => x + y) 1)
```

`let` bindings are not in WHNF:

```lean
/- info: 1 -/
#eval whnf' `(let x : Nat := 1; x)
```

And again some tricky examples:

```lean
?x 0 1 -- Assuming `?x` is assigned (e.g. to `Nat.add`), its application is not
       -- in WHNF.
h 0 1  -- Assuming `h` is a local definition (e.g. with value `Nat.add`), its
       -- application is not in WHNF.
```

Returning to the tactic that motivated this section, let us write a function
that matches a type of the form `P ∧ Q`, avoiding extra computation. WHNF
makes it easy:

```lean
def matchAndReducing (e : Expr) : MetaM (Option (Expr × Expr)) := do
  match ← whnf e with
  | (.app (.app (.const ``And _) P) Q) => return some (P, Q)
  | _ => return none
```

By using `whnf`, we ensure that if `e` evaluates to something of the form `P
∧ Q`, we'll notice. But at the same time, we don't perform any unnecessary
computation in `P` or `Q`.

However, our 'no unnecessary computation' mantra also means that if we want to
perform deeper matching on an expression, we need to use `whnf` multiple times.
Suppose we want to match a type of the form `P ∧ Q ∧ R`. The correct way to do
this uses `whnf` twice:

```lean
def matchAndReducing₂ (e : Expr) : MetaM (Option (Expr × Expr × Expr)) := do
  match ← whnf e with
  | (.app (.app (.const ``And _) P) e') =>
    match ← whnf e' with
    | (.app (.app (.const ``And _) Q) R) => return some (P, Q, R)
    | _ => return none
  | _ => return none
```

This sort of deep matching up to computation could be automated. But until
someone builds this automation, we have to figure out the necessary `whnf`s
ourselves.


## Definitional Equality

As mentioned, definitional equality is equality up to computation. Two
expressions `t` and `s` are definitionally equal or *defeq* (at the current
transparency) if their normal forms (at the current transparency) are equal.

To check whether two expressions are defeq, use `Lean.Meta.isDefEq` with type
signature

```lean
isDefEq : Expr → Expr → MetaM Bool
```

Even though definitional equality is defined in terms of normal forms, `isDefEq`
does not actually compute the normal forms of its arguments, which would be very
expensive. Instead, it tries to "match up" `t` and `s` using as few reductions
as possible. This is a necessarily heuristic endeavour and when the heuristics
misfire, `isDefEq` can become very expensive. In the worst case, it may have to
reduce `s` and `t` so often that they end up in normal form anyway. But usually
the heuristics are good and `isDefEq` is reasonably fast.

If expressions `t` and `u` contain assignable metavariables, `isDefEq` may
assign these metavariables to make `t` defeq to `u`. We also say that `isDefEq`
*unifies* `t` and `u`; such unification queries are sometimes written `t =?= u`.
For instance, the unification `List ?m =?= List Nat` succeeds and assigns `?m :=
Nat`. The unification `Nat.succ ?m =?= n + 1` succeeds and assigns `?m := n`.
The unification `?m₁ + ?m₂ + ?m₃ =?= m + n - k` fails and no metavariables are
assigned (even though there is a 'partial match' between the expressions).

Whether `isDefEq` considers a metavariable assignable is determined by two
factors:

1. The metavariable's depth must be equal to the current `MetavarContext` depth.
   See the [Metavariable Depth section](metavariables.md#metavariable-depth).
2. Each metavariable has a *kind* (a value of type `MetavarKind`) whose sole
   purpose is to modify the behaviour of `isDefEq`. Possible kinds are:
   - Natural: `isDefEq` may freely assign the metavariable. This is the default.
   - Synthetic: `isDefEq` may assign the metavariable, but avoids doing so if
     possible. For example, suppose `?n` is a natural metavariable and `?s` is a
     synthetic metavariable. When faced with the unification problem
     `?s =?= ?n`, `isDefEq` assigns `?n` rather than `?s`.
   - Synthetic opaque: `isDefEq` never assigns the metavariable.
