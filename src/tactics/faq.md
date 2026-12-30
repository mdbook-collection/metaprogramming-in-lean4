# FAQ

In this section, we collect common patterns that are used during writing tactics,
to make it easy to find common patterns.

**Q: How do I use goals?**

A: Goals are represented as metavariables. The module `Lean.Elab.Tactic.Basic`
has many functions to add new goals, switch goals, etc.

**Q: How do I get the main goal?**

A: Use `Lean.Elab.Tactic.getMainGoal`.

```lean
open Lean Elab Tactic Meta in

elab "faq_main_goal" : tactic => withMainContext do
  let goal ← getMainGoal
  let goalType ← goal.getType
  Lean.logInfo f!"goal: {← ppExpr goalType}"

/- info: goal: 1 = 1 -/
example : 1 = 1 := by
  faq_main_goal
  rfl
```

**Q: How do I get the list of goals?**

A: Use `getGoals`.

```lean
open Lean Elab Tactic Meta in

elab "faq_get_goals" : tactic => withMainContext do
  let goals ← getGoals
  for goal in goals do
    let goalType ← goal.getType
    Lean.logInfo f!"goal type: {← ppExpr goalType}"


/-
info: goal type: false = true
---
info: goal type: true = true
-/
example (b : Bool) : b = true := by
  cases b
  faq_get_goals
  · sorry
  · rfl
```

**Q: How do I get the current hypotheses for a goal?**

A: Use `Lean.MonadLCtx.getLCtx` which provides the local context, and then
iterate on the `LocalDeclaration`s of the `LocalContext`.

```lean
open Lean Elab Tactic Meta in

elab "faq_get_hypotheses" : tactic => withMainContext do
  let ctx ← MonadLCtx.getLCtx -- get the local context.
  for decl in ctx do
    let declExpr := decl.toExpr -- Find the expression of the declaration.
    let declType := decl.type -- Find the type of the declaration.
    let declName := decl.userName -- Find the name of the declaration.

    -- we drop the number suffix for printing
    let displayDeclExpr : Expr → Name := fun expr =>
      match expr.fvarId!.name with
      | .num parent _ => parent
      | name => name

    Lean.logInfo <|
      f!"local decl:\n" ++
      f!"  name: {declName}\n" ++
      f!"  expr: {displayDeclExpr declExpr}\n" ++
      f!"  type: {← ppExpr declType}"

/-
info: local decl:
  name: _example
  expr: _uniq
  type: 1 = 1 → 2 = 2 → 3 = 3
---
info: local decl:
  name: _H1
  expr: _uniq
  type: 1 = 1
---
info: local decl:
  name: _H2
  expr: _uniq
  type: 2 = 2
-/
example (_H1 : 1 = 1) (_H2 : 2 = 2): 3 = 3 := by
  faq_get_hypotheses
  rfl
```

**Q: How do I evaluate a tactic?**

A: Use `Lean.Elab.Tactic.evalTactic: Syntax → TacticM Unit` which evaluates a
given tactic syntax. One can create tactic syntax using the macro
`` `(tactic| ⋯)``.

For example, one could call `try rfl` with the piece of code:

```lean
Lean.Elab.Tactic.evalTactic (← `(tactic| try rfl))
```

**Q: How do I check if two expressions are equal?**

A: Use `Lean.Meta.isExprDefEq <expr-1> <expr-2>`.

```lean
/- info: Lean.Meta.isExprDefEq (t s : Lean.Expr) : Lean.MetaM Bool -/
#check Lean.Meta.isExprDefEq
```

**Q: How do I throw an error from a tactic?**

A: Use `throwTacticEx <tactic-name> <goal-mvar> <error>`.

```lean
elab "faq_throw_error" : tactic =>
  Lean.Elab.Tactic.withMainContext do
    let goal ← Lean.Elab.Tactic.getMainGoal
    Lean.Meta.throwTacticEx `faq_throw_error goal "throwing an error at the current goal"

/-
error: Tactic `faq_throw_error` failed: throwing an error at the current goal

b : Bool
⊢ b = true
-/
example (b : Bool) : b = true := by
  faq_throw_error
```

**Q: What is the difference between `Lean.Elab.Tactic.*` and `Lean.Meta.Tactic.*`?**

A: `Lean.Meta.Tactic.*` contains low level code that uses the `Meta` monad to
implement basic features such as rewriting. `Lean.Elab.Tactic.*` contains
high-level code that connects the low level development in `Lean.Meta` to the
tactic infrastructure and the parsing front-end.
