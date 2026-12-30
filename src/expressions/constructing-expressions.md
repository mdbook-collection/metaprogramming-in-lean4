# Constructing Expressions

## Constants

The simplest expressions we can construct are constants.
We use the `const` constructor and give it a name and a list of universe levels.
Most of our examples only involve non-universe-polymorphic constants,
in which case the list is empty.

We also show a second form where we write the name with double backticks.
This checks that the name in fact refers to a defined constant,
which is useful to avoid typos.

```lean
open Lean

def z' := Expr.const `Nat.zero []

/- info: Lean.Expr.const `Nat.zero [] -/
#eval z'

def z := Expr.const ``Nat.zero []

/- info: Lean.Expr.const `Nat.zero [] -/
#eval z
```

The double-backtick variant also resolves the given name, making it fully-qualified.
To illustrate this mechanism, here are two further examples.
The first expression, `z₁`, is unsafe:
if we use it in a context where the `Nat` namespace is not open,
Lean will complain that there is no constant called `zero` in the environment.
In contrast, the second expression, `z₂`,
contains the fully-qualified name `Nat.zero` and does not have this problem.

```lean
open Nat

def z₁ := Expr.const `zero []

/- info: Lean.Expr.const `zero [] -/
#eval z₁

def z₂ := Expr.const ``zero []

/- info: Lean.Expr.const `Nat.zero [] -/
#eval z₂
```

## Function Applications

The next class of expressions we consider are function applications.
These can be built using the `app` constructor,
with the first argument being an expression for the function
and the second being an expression for the argument.

Here are two examples.
The first is simply a constant applied to another.
The second is a recursive definition giving an expression as a function of a natural number.

```lean
def one := Expr.app (.const ``Nat.succ []) z

/- info: Lean.Expr.app (Lean.Expr.const `Nat.succ []) (Lean.Expr.const `Nat.zero []) -/
#eval one

def natExpr: Nat → Expr
| 0     => z
| n + 1 => .app (.const ``Nat.succ []) (natExpr n)
```

Next we use the variant `mkAppN` which allows application with multiple arguments.

```lean
def sumExpr : Nat → Nat → Expr
| n, m => mkAppN (.const ``Nat.add []) #[natExpr n, natExpr m]
```

As you may have noticed, we didn't show `#eval` outputs for the two last functions.
That's because the resulting expressions can grow so large
that it's hard to make sense of them.

## Lambda Abstractions

We next use the constructor `lam`
to construct a simple function which takes any natural number `x` and returns `Nat.zero`.
The argument `BinderInfo.default` says that `x` is an explicit argument
(rather than an implicit or typeclass argument).

```lean
def constZero : Expr :=
  .lam `x (.const ``Nat []) (.const ``Nat.zero []) BinderInfo.default

/-
info: Lean.Expr.lam `x (Lean.Expr.const `Nat []) (Lean.Expr.const `Nat.zero []) (Lean.BinderInfo.default)
-/
#eval constZero
```

As a more elaborate example which also involves universe levels,
here is the `Expr` that represents `List.map (λ x => Nat.add x 1) []`
(broken up into several definitions to make it somewhat readable):

```lean
def nat : Expr := .const ``Nat []

def addOne : Expr :=
  .lam `x nat
    (mkAppN (.const ``Nat.add []) #[.bvar 0, mkNatLit 1])
    BinderInfo.default

def mapAddOneNil : Expr :=
  let levelZero := Lean.Level.zero
  mkAppN (.const ``List.map [levelZero, levelZero])
    #[nat, nat, addOne, .app (.const ``List.nil [levelZero]) nat]
```

With a little trick (more about which in the Elaboration chapter),
we can turn our `Expr` into a Lean term, which allows us to inspect it more easily.

```lean
elab "mapAddOneNil" : term => return mapAddOneNil

/- info: List.map (fun x => x.add 1) [] : List Nat -/
#check mapAddOneNil

set_option pp.universes true in
set_option pp.explicit true in

/-
info: @List.map.{0, 0} Nat Nat (fun x => x.add (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))
  (@List.nil.{0} Nat) : List.{0} Nat
-/
#check mapAddOneNil

/- info: [] -/
#reduce mapAddOneNil
```

In the next chapter we explore the `MetaM` monad,
which, among many other things,
allows us to more conveniently construct and destruct larger expressions.
