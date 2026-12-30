# Extracting information

* Extract the goal: `Lean.Elab.Tactic.getMainGoal`

  Use as `let goal ← Lean.Elab.Tactic.getMainGoal`
* Extract the declaration out of a metavariable: `mvarId.getDecl`
  when `mvarId : Lean.MVarId` is in context.
  For instance, `mvarId` could be the goal extracted using `getMainGoal`
* Extract the type of a metavariable: `mvarId.getType`
  when `mvarId : Lean.MVarId` is in context.
* Extract the type of the main goal: `Lean.Elab.Tactic.getMainTarget`

  Use as `let goal_type ← Lean.Elab.Tactic.getMainTarget`

  Achieves the same as
```lean
let goal ← Lean.Elab.Tactic.getMainGoal
let goal_type ← goal.getType
```
* Extract local context: `Lean.MonadLCtx.getLCtx`

  Use as `let lctx ← Lean.MonadLCtx.getLCtx`
* Extract the name of a declaration: `Lean.LocalDecl.userName ldecl`
  when `ldecl : Lean.LocalDecl` is in context
* Extract the type of an expression: `Lean.Meta.inferType expr`
  when `expr : Lean.Expr` is an expression in context

  Use as `let expr_type ← Lean.Meta.inferType expr`
