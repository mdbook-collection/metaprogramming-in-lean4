# Unexpanders
While delaborators are obviously quite powerful it is quite often not necessary
to use them. If you look in the Lean compiler for `@[delab` or rather `@[builtin_delab`
(a special version of the `delab` attribute for compiler use, we don't care about it),
you will see there are quite few occurrences of it. This is because the majority
of pretty printing is in fact done by so called unexpanders. Unlike delaborators
they are of type `Lean.PrettyPrinter.Unexpander` which in turn is an alias for
`Syntax → Lean.PrettyPrinter.UnexpandM Syntax`. As you can see, they are
`Syntax` to `Syntax` translations, quite similar to macros, except that they
are supposed to be the inverse of macros. The `UnexpandM` monad is quite a lot
weaker than `DelabM` but it still has:

- `MonadQuotation` for syntax quotations
- The ability to throw errors, although not very informative ones: `throw ()`
  is the only valid one

Unexpanders are always specific to applications of one constant. They are registered
using the `app_unexpander` attribute, followed by the name of said constant. The unexpander
is passed the entire application of the constant after the `Expr` has been delaborated,
without implicit arguments. Let's see this in action:

```lean
def myid {α : Type} (x : α) := x

@[app_unexpander myid]
def unexpMyId : Unexpander
  -- hygiene disabled so we can actually return `id` without macro scopes etc.
  | `($_myid $arg) => set_option hygiene false in `(id $arg)
  | `($_myid) => pure $ mkIdent `id

/- info: id 12 : Nat -/
#check myid 12

set_option pp.mvars false in
/- info: id : ?_ → ?_ -/
#check (myid)
```

For a few nice examples of unexpanders you can take a look at
[NotationExtra](https://github.com/leanprover/lean4/blob/master/src/Init/NotationExtra.lean)

## Handling nested parentheses

Since the delaborator runs before the parenthesizer, the expression given to the unexpander lacks
parentheses. This means that any pattern that has them will fail to match. For example, this
unexpander fails:

```lean
def removeId {α} (x : α) := x

@[app_unexpander removeId]
def unexpRemoveId : Unexpander
  | `($_removeId (id $arg)) => pure arg
  | _ => throw ()

/- info: removeId (id 42) : Nat -/
#check removeId (id 42)
```

We can work around this issue with a nested `match`:

```lean
def removeId' {α} (x : α) := x

@[app_unexpander removeId']
def unexpRemoveId' : Unexpander
  | `($_removeId' $arg) =>
    match arg with
      | `(id $arg) => pure arg
      | _ => throw ()
  | _ => throw ()

/- info: 42 : Nat -/
#check removeId' (id 42)
```

## Mini project
As per usual, we will tackle a little mini project at the end of the chapter.
This time we build our own unexpander for a mini programming language.
Note that many ways to define syntax already have generation of the required
pretty printer code built-in, e.g. `infix`, and `notation` (however not `macro_rules`).
So, for easy syntax, you will never have to do this yourself.

```lean
declare_syntax_cat lang
syntax num   : lang
syntax ident : lang
syntax "let " ident " := " lang " in " lang: lang
syntax "[Lang| " lang "]" : term

inductive LangExpr
  | numConst : Nat → LangExpr
  | ident    : String → LangExpr
  | letE     : String → LangExpr → LangExpr → LangExpr

macro_rules
  | `([Lang| $x:num ]) => `(LangExpr.numConst $x)
  | `([Lang| $x:ident]) => `(LangExpr.ident $(Lean.quote (toString x.getId)))
  | `([Lang| let $x:ident := $v:lang in $b:lang]) => `(LangExpr.letE $(Lean.quote (toString x.getId)) [Lang| $v] [Lang| $b])

instance : Coe NumLit (TSyntax `lang) where
  coe s := ⟨s.raw⟩

instance : Coe Ident (TSyntax `lang) where
  coe s := ⟨s.raw⟩

/-
info: LangExpr.letE "foo" (LangExpr.numConst 12)
  (LangExpr.letE "bar" (LangExpr.ident "foo") (LangExpr.ident "foo")) : LangExpr
-/
#check [Lang|
  let foo := 12 in
  let bar := foo in
  foo
]
```

As you can see, the pretty printing output right now is rather ugly to look at.
We can do better with an unexpander:

```lean
@[app_unexpander LangExpr.numConst]
def unexpandNumConst : Unexpander
  | `($_numConst $x:num) => `([Lang| $x])
  | _ => throw ()

@[app_unexpander LangExpr.ident]
def unexpandIdent : Unexpander
  | `($_ident $x:str) =>
    let str := x.getString
    let name := mkIdent $ Name.mkSimple str
    `([Lang| $name])
  | _ => throw ()

@[app_unexpander LangExpr.letE]
def unexpandLet : Unexpander
  | `($_letE $x:str [Lang| $v:lang] [Lang| $b:lang]) =>
    let str := x.getString
    let name := mkIdent $ Name.mkSimple str
    `([Lang| let $name := $v in $b])
  | _ => throw ()

/- info: [Lang| let foo := 12 in foo] : LangExpr -/
#check [Lang|
  let foo := 12 in foo
]

/- info: [Lang| let foo := 12 in let bar := foo in foo] : LangExpr -/
#check [Lang|
  let foo := 12 in
  let bar := foo in
  foo
]
```

That's much better! As always, we encourage you to extend the language yourself
with things like parenthesized expressions, more data values, quotations for
`term` or whatever else comes to your mind.
