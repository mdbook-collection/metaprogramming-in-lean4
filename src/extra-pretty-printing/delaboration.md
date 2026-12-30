# Delaboration
As its name suggests, the delaborator is in a sense the opposite of the
elaborator. The job of the delaborator is to take an `Expr` produced by
the elaborator and turn it back into a `Syntax` which, if elaborated,
should produce an `Expr` that behaves equally to the input one.

Delaborators have the type `Lean.PrettyPrinter.Delaborator.Delab`. This
is an alias for `DelabM Syntax`, where `DelabM` is the delaboration monad.
All of this machinery is defined [here](https://github.com/leanprover/lean4/blob/master/src/Lean/PrettyPrinter/Delaborator/Basic.lean).
`DelabM` provides us with quite a lot of options you can look up in the documentation
(TODO: Docs link). We will merely highlight the most relevant parts here.

- It has a `MonadQuotation` instance which allows us to declare `Syntax` objects
  using the familiar quotation syntax.
- It can run `MetaM` code.
- It has a `MonadExcept` instance for throwing errors.
- It can interact with `pp` options using functions like `whenPPOption`.
- You can obtain the current subexpression using `SubExpr.getExpr`. There is
  also an entire API defined around this concept in the `SubExpr` module.

## Making our own
Like so many things in metaprogramming the elaborator is based on an attribute,
in this case the `delab` one. `delab` expects a `Name` as an argument,
this name has to start with the name of an `Expr` constructor, most commonly
`const` or `app`. This constructor name is then followed by the name of the
constant we want to delaborate. For example, if we want to delaborate a function
`foo` in a special way we would use `app.foo`. Let's see this in action:

```lean
import Lean

open Lean PrettyPrinter Delaborator SubExpr

def foo : Nat → Nat := fun _x => 42

@[delab app.foo]
def delabFoo : Delab := do
  `(1)

/- info: 1 : Nat → Nat -/
#check (foo)

/- info: 1 : Nat -/
#check foo 13 -- full applications are also pretty printed this way
```

This is obviously not a good delaborator since reelaborating this `Syntax`
will not yield the same `Expr`. Like with many other metaprogramming
attributes we can also overload delaborators:

```lean
@[delab app.foo]
def delabfoo2 : Delab := do
  `(2)

/- info: 2 : Nat → Nat -/
#check (foo)
```

The mechanism for figuring out which one to use is the same as well. The
delaborators are tried in order, in reverse order of registering, until one
does not throw an error, indicating that it "feels unresponsible for the `Expr`".
In the case of delaborators, this is done using `failure`:

```lean
@[delab app.foo]
def delabfoo3 : Delab := do
  failure
  `(3)

/- info: 2 : Nat → Nat -/
#check (foo) -- still 2 since 3 failed
```

In order to write a proper delaborator for `foo`, we will have to use some
slightly more advanced machinery though:

```lean
@[delab app.foo]
def delabfooFinal : Delab := do
  let e ← getExpr
  guard $ e.isAppOfArity' `foo 1 -- only delab full applications this way
  let fn := mkIdent `fooSpecial
  let arg ← withAppArg delab
  `($fn $arg)

/- info: fooSpecial 42 : Nat -/
#check foo 42

/- info: 2 : Nat → Nat -/
#check (foo) -- still 2 since 3 failed
```

Can you extend `delabFooFinal` to also account for non full applications?
