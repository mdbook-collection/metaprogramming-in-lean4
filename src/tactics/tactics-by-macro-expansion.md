# Tactics by Macro Expansion

Just like many other parts of the Lean 4 infrastructure, tactics too can be
declared by lightweight macro expansion.

For example, we build an example of a `custom_sorry_macro` that elaborates into
a `sorry`. We write this as a macro expansion, which expands the piece of syntax
`custom_sorry_macro` into the piece of syntax `sorry`:

```lean
import Lean.Elab.Tactic

macro "custom_sorry_macro" : tactic => `(tactic| sorry)


example : 1 = 42 := by
  custom_sorry_macro
```

## Implementing `trivial`: Extensible Tactics by Macro Expansion

As more complex examples, we can write a tactic such as `custom_tactic`, which
is initially completely unimplemented, and can be extended with more tactics.
We start by simply declaring the tactic with no implementation:

```lean
syntax "custom_tactic" : tactic

/- error: Tactic `tacticCustom_tactic` has not been implemented -/
example : 42 = 42 := by
  custom_tactic
  sorry
```

We will now add the `rfl` tactic into `custom_tactic`, which will allow us to
prove the previous theorem

```lean
macro_rules
| `(tactic| custom_tactic) => `(tactic| rfl)

example : 42 = 42 := by
  custom_tactic
```

We can now try a harder problem, that cannot be immediately dispatched by `rfl`:

```lean
/-
error: Tactic `rfl` failed: The left-hand side
  43 = 43
is not definitionally equal to the right-hand side
  42 = 42

⊢ 43 = 43 ∧ 42 = 42
-/
example : 43 = 43 ∧ 42 = 42 := by
  custom_tactic
```

We extend the `custom_tactic` tactic with a tactic that tries to break `And`
down with `apply And.intro`, and then (recursively (!)) applies `custom_tactic`
to the two cases with `(<;> trivial)` to solve the generated subcases `43 = 43`,
`42 = 42`.

```lean
macro_rules
| `(tactic| custom_tactic) => `(tactic| apply And.intro <;> custom_tactic)
```

The above declaration uses `<;>` which is a *tactic combinator*. Here, `a <;> b`
means "run tactic `a`, and apply "b" to each goal produced by `a`". Thus,
`And.intro <;> custom_tactic` means "run `And.intro`, and then run
`custom_tactic` on each goal". We test it out on our previous theorem and see
that we dispatch the theorem.

```lean
example : 43 = 43 ∧ 42 = 42 := by
  custom_tactic
```

In summary, we declared an extensible tactic called `custom_tactic`. It
initially had no elaboration at all. We added the `rfl` as an elaboration of
`custom_tactic`, which allowed it to solve the goal `42 = 42`. We then tried a
harder theorem, `43 = 43 ∧ 42 = 42` which `custom_tactic` was unable to solve.
We were then able to enrich `custom_tactic` to split "and" with `And.intro`, and
also *recursively* call `custom_tactic` in the two subcases.

## Implementing `<;>`: Tactic Combinators by Macro Expansion

Recall that in the previous section, we said that `a <;> b` meant "run `a`, and
then run `b` for all goals". In fact, `<;>` itself is a tactic macro. In this
section, we will implement the syntax `a and_then b` which will stand for
"run `a`, and then run `b` for all goals".

```lean
-- 1. We declare the syntax `and_then`
syntax tactic " and_then " tactic : tactic

-- 2. We write the expander that expands the tactic
--    into running `a`, and then running `b` on all goals produced by `a`.
macro_rules
| `(tactic| $a:tactic and_then $b:tactic) =>
    `(tactic| $a:tactic; all_goals $b:tactic)

-- 3. We test this tactic.
theorem test_and_then: 1 = 1 ∧ 2 = 2 := by
  apply And.intro and_then rfl

/-
info: theorem test_and_then : 1 = 1 ∧ 2 = 2 :=
⟨Eq.refl 1, Eq.refl 2⟩
-/
#print test_and_then
```
