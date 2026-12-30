# Exploring `TacticM`

## The simplest tactic: `sorry`

In this section, we wish to write a tactic that fills the proof with sorry:

```lean
example : 1 = 2 := by
  custom_sorry
```

We begin by declaring such a tactic:

```lean
elab "custom_sorry_0" : tactic => do
  return


example : 1 = 2 := by
  custom_sorry_0
  -- unsolved goals: ⊢ 1 = 2
  guard_target =ₛ 1 = 2
  sorry
```

This defines a syntax extension to Lean, where we are naming the piece of syntax
`custom_sorry_0` as living in `tactic` syntax category. This informs the
elaborator that, in the context of elaborating `tactic`s, the piece of syntax
`custom_sorry_0` must be elaborated as what we write to the right-hand-side of
the `=>` (the actual implementation of the tactic).

Next, we write a term in `TacticM Unit` to fill in the goal with `sorryAx α`,
which can synthesize an artificial term of type `α`. To do this, we first access
the goal with `Lean.Elab.Tactic.getMainGoal : Tactic MVarId`, which returns the
main goal, represented as a metavariable. Recall that under
types-as-propositions, the type of our goal must be the proposition that `1 = 2`.
We check this by printing the type of `goal`.

But first we need to start our tactic with `Lean.Elab.Tactic.withMainContext`,
which computes in `TacticM` with an updated context.

```lean
open Lean Elab Tactic Meta in

elab "custom_sorry_1" : tactic => withMainContext do
  let goal ← getMainGoal
  let goalDecl ← goal.getDecl
  let goalType := goalDecl.type
  Lean.logInfo f!"raw goal type: {goalType}"
  Lean.logInfo f!"goal type: {← ppExpr goalType}"


/-
info: raw goal type: Eq.{1} Nat (OfNat.ofNat.{0} Nat 1 (instOfNatNat 1)) (OfNat.ofNat.{0} Nat 2 (instOfNatNat 2))
---
info: goal type: 1 = 2
-/
example : 1 = 2 := by
  custom_sorry_1

  -- unsolved goals: ⊢ 1 = 2
  guard_target =ₛ 1 = 2

  sorry
```

To `sorry` the goal, we can use the helper `Lean.Elab.admitGoal`:

```lean
open Lean Elab Tactic in

elab "custom_sorry_2" : tactic => withMainContext do
  let goal ← getMainGoal
  admitGoal goal

/- warning: declaration uses `sorry` -/
theorem test_custom_sorry : 1 = 2 := by
  custom_sorry_2

/-
info: theorem test_custom_sorry : 1 = 2 :=
sorry
-/
#print test_custom_sorry
```

And we no longer have the error `unsolved goals: ⊢ 1 = 2`.

## The `custom_assump` tactic: Accessing Hypotheses

In this section, we will learn how to access the hypotheses to prove a goal. In
particular, we shall attempt to implement a tactic `custom_assump`, which looks
for an exact match of the goal among the hypotheses, and solves the theorem if
possible.

In the example below, we expect `custom_assump` to use `(H2 : 2 = 2)` to solve
the goal `(2 = 2)`:

```lean
theorem assump_correct (H1 : 1 = 1) (H2 : 2 = 2) : 2 = 2 := by
  custom_assump

#print assump_correct
-- theorem assump_correct : 1 = 1 → 2 = 2 → 2 = 2 :=
-- fun H1 H2 => H2
```

When we do not have a matching hypothesis to the goal, we expect the tactic
`custom_assump` to throw an error, telling us that we cannot find a hypothesis
of the type we are looking for:

```lean
theorem assump_wrong (H1 : 1 = 1) : 2 = 2 := by
  custom_assump

#print assump_wrong
-- tactic 'custom_assump' failed, unable to find matching hypothesis of type (2 = 2)
-- H1 : 1 = 1
-- ⊢ 2 = 2
```

We begin by accessing the goal and the type of the goal so we know what we
are trying to prove. The `goal` variable will soon be used to help us create
error messages.

```lean
open Lean Elab Tactic Meta in

elab "custom_assump_0" : tactic => withMainContext do
    let goalType ← getMainTarget
    Lean.logInfo f!"raw goal type: {goalType}"
    Lean.logInfo f!"goal type: {← ppExpr goalType}"


/-
info: raw goal type: Eq.{1} Nat (OfNat.ofNat.{0} Nat 2 (instOfNatNat 2)) (OfNat.ofNat.{0} Nat 2 (instOfNatNat 2))
---
info: goal type: 2 = 2
-/
example (H1 : 1 = 1) (H2 : 2 = 2): 2 = 2 := by
  custom_assump_0

  -- unsolved goals
  -- H1 : 1 = 1
  -- H2 : 2 = 2
  -- ⊢ 2 = 2
  guard_hyp H1 :ₛ 1 = 1
  guard_hyp H2 :ₛ 2 = 2
  guard_target =ₛ 2 = 2

  sorry


/-
info: raw goal type: Eq.{1} Nat (OfNat.ofNat.{0} Nat 2 (instOfNatNat 2)) (OfNat.ofNat.{0} Nat 2 (instOfNatNat 2))
---
info: goal type: 2 = 2
-/
example (H1 : 1 = 1): 2 = 2 := by
  custom_assump_0

  -- unsolved goals
  -- H1 : 1 = 1
  -- ⊢ 2 = 2
  guard_hyp H1 :ₛ 1 = 1
  guard_target =ₛ 2 = 2

  sorry
```

Next, we access the list of hypotheses, which are stored in a data structure
called `LocalContext`. This is accessed via `Lean.MonadLCtx.getLCtx`. The
`LocalContext` contains `LocalDeclaration`s, from which we can extract
information such as the name that is given to declarations (`.userName`), the
expression of the declaration (`.toExpr`). Let's write a tactic called
`list_local_decls` that prints the local declarations:

```lean
open Lean Elab Tactic Meta in

elab "list_local_decls_1" : tactic => withMainContext do
  let ctx ← Lean.MonadLCtx.getLCtx -- get the local context.
  for decl in ctx do
    let declExpr := decl.toExpr -- Find the expression of the declaration.
    let declName := decl.userName -- Find the name of the declaration.

    -- we drop the number suffix for printing
    let displayDeclExpr : Expr → Name := fun expr =>
      match expr.fvarId!.name with
      | .num parent _ => parent
      | name => name

    Lean.logInfo <|
      f!"local decl:\n" ++
      f!"  name: {declName}\n" ++
      f!"  expr: {displayDeclExpr declExpr}"

/-
info: local decl:
  name: _example
  expr: _uniq
---
info: local decl:
  name: _H1
  expr: _uniq
---
info: local decl:
  name: _H2
  expr: _uniq
-/
example (_H1 : 1 = 1) (_H2 : 2 = 2): 1 = 1 := by
  list_local_decls_1
  rfl
```

Recall that we are looking for a local declaration that has the same type as the
hypothesis. We get the type of `LocalDecl` by calling
`Lean.Meta.inferType` on the local declaration's expression.

```lean
open Lean Elab Tactic Meta in

elab "list_local_decls_2" : tactic => withMainContext do
  let ctx ← MonadLCtx.getLCtx -- get the local context.
  for decl in ctx do
    let declExpr := decl.toExpr -- Find the expression of the declaration.
    let declName := decl.userName -- Find the name of the declaration.
    let declType ← inferType declExpr -- **NEW:** Find the type.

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
  type: 1 = 1 → 2 = 2 → 1 = 1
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
example (_H1 : 1 = 1) (_H2 : 2 = 2): 1 = 1 := by
  list_local_decls_2
  rfl
```

We check if the type of the `LocalDecl` is equal to the goal type with
`Lean.Meta.isExprDefEq`. See that we check if the types are equal at `eq?`, and
we print that `H1` has the same type as the goal
(`local decl[EQUAL? true]: name: H1`), and we print that `H2` does not have the
same type (`local decl[EQUAL? false]: name: H2 `):

```lean
open Lean Elab Tactic Meta in

elab "list_local_decls_3" : tactic => withMainContext do
  let goalType ← getMainTarget
  let ctx ← MonadLCtx.getLCtx -- get the local context.
  for decl in ctx do
    let declExpr := decl.toExpr -- Find the expression of the declaration.
    let declName := decl.userName -- Find the name of the declaration.
    let declType ← inferType declExpr -- Find the type.
    let eq? ← isExprDefEq declType goalType -- **NEW** Check if type equals goal type.
    Lean.logInfo f!"local decl[EQUAL? {eq?}]: name: {declName}"

/-
info: local decl[EQUAL? false]: name: _example
---
info: local decl[EQUAL? true]: name: _H1
---
info: local decl[EQUAL? false]: name: _H2
-/
example (_H1 : 1 = 1) (_H2 : 2 = 2): 1 = 1 := by
  list_local_decls_3
  rfl
```

Finally, we put all of these parts together to write a tactic that loops over
all declarations and finds one with the correct type. We loop over declarations
with `lctx.findDeclM?`. We infer the type of declarations with
`Lean.Meta.inferType`. We check that the declaration has the same type as the
goal with `Lean.Meta.isExprDefEq`:

```lean
open Lean Elab Tactic Meta in

elab "custom_assump_1" : tactic => withMainContext do
  let goalType ← getMainTarget
  let lctx ← MonadLCtx.getLCtx
  -- Iterate over the local declarations...
  let matching_expr? ← lctx.findDeclM? fun ldecl: Lean.LocalDecl => do
    let declExpr := ldecl.toExpr -- Find the expression of the declaration.
    let declType ← inferType declExpr -- Find the type.
    -- Check if type equals goal type.
    if (← isExprDefEq declType goalType) then
      -- If equal, success!
      return some declExpr
    else
      -- Not found.
      return none
  match matching_expr? with
  | some matching_expr => Lean.logInfo f!"matching_expr: {← ppExpr matching_expr}"
  | none => Lean.logInfo f!"matching_expr: none"

/- info: matching_expr: _H2 -/
example (_H1 : 1 = 1) (_H2 : 2 = 2) : 2 = 2 := by
  custom_assump_1
  rfl

/- info: matching_expr: none -/
example (_H1 : 1 = 1) : 2 = 2 := by
  custom_assump_1
  rfl
```

Now that we are able to find the matching expression, we need to close the
theorem by using the match. We do this with `Lean.Elab.Tactic.closeMainGoal`.
When we do not have a matching expression, we throw an error with
`Lean.Meta.throwTacticEx`, which allows us to report an error corresponding to a
given goal. When throwing this error, we format the error using `m!"..."` which
builds a `MessageData`. This provides nicer error messages than using `f!"..."`
which builds a `Format`. This is because `MessageData` also runs *delaboration*,
which allows it to convert raw Lean terms like
`(Eq.{1} Nat (OfNat.ofNat.{0} Nat 2 (instOfNatNat 2)) (OfNat.ofNat.{0} Nat 2 (instOfNatNat 2)))`
into readable strings like`(2 = 2)`. The full code listing given below shows how
to do this:

```lean
open Lean Elab Tactic Meta in

elab "custom_assump_2" : tactic => withMainContext do
  let goal ← getMainGoal
  let goalType ← getMainTarget
  let ctx ← Lean.MonadLCtx.getLCtx
  let option_matching_expr ← ctx.findDeclM? fun decl: Lean.LocalDecl => do
    let declExpr := decl.toExpr
    let declType ← inferType declExpr
    if ← isExprDefEq declType goalType then
      return Option.some declExpr
    else
      return Option.none
  match option_matching_expr with
  | some e => closeMainGoal `custom_assump_2 e
  | none =>
    throwTacticEx `custom_assump_2 goal
      (m!"unable to find matching hypothesis of type ({goalType})")

example (_H1 : 1 = 1) (H2 : 2 = 2) : 2 = 2 := by
  custom_assump_2

/-
error: Tactic `custom_assump_2` failed: unable to find matching hypothesis of type (2 = 2)

H1 : 1 = 1
⊢ 2 = 2
-/
example (H1 : 1 = 1) : 2 = 2 := by
  custom_assump_2
```

## Tweaking the context

Until now, we've only performed read-like operations with the context. But what
if we want to change it? In this section we will see how to change the order of
goals and how to add content to it (new hypotheses).

Then, after elaborating our terms, we will need to use the helper function
`Lean.Elab.Tactic.liftMetaTactic`, which allows us to run computations in
`MetaM` while also giving us the goal `MVarId` for us to play with. In the end
of our computation, `liftMetaTactic` expects us to return a `List MVarId` as the
resulting list of goals.

The only substantial difference between `custom_let` and `custom_have` is that
the former uses `Lean.MVarId.define` and the later uses `Lean.MVarId.assert`:

```lean
open Lean.Elab.Tactic in

elab "custom_let " n:ident " : " t:term " := " v:term : tactic => withMainContext do
  let t ← elabTerm t none
  let v ← elabTermEnsuringType v t
  liftMetaTactic fun mvarId => do
    let mvarIdNew ← mvarId.define n.getId t v
    let (_, mvarIdNew) ← mvarIdNew.intro1P
    return [mvarIdNew]

open Lean.Elab.Tactic in

elab "custom_have " n:ident " : " t:term " := " v:term : tactic => withMainContext do
  let t ← elabTerm t none
  let v ← elabTermEnsuringType v t
  liftMetaTactic fun mvarId => do
    let mvarIdNew ← mvarId.assert n.getId t v
    let (_, mvarIdNew) ← mvarIdNew.intro1P
    return [mvarIdNew]

theorem test_faq_have : True := by
  custom_let n : Nat := 5
  custom_have h : n = n := rfl

  -- n : Nat := 5
  -- h : n = n
  -- ⊢ True
  guard_hyp n :ₛ Nat := 5
  guard_hyp h :ₛ n = n
  guard_target =ₛ True

  trivial
```

## "Getting" and "Setting" the list of goals

To illustrate these, let's build a tactic that can reverse the list of goals.
We can use `Lean.Elab.Tactic.getGoals` and `Lean.Elab.Tactic.setGoals`:

```lean
elab "reverse_goals" : tactic =>
  Lean.Elab.Tactic.withMainContext do
    let goals : List Lean.MVarId ← Lean.Elab.Tactic.getGoals
    Lean.Elab.Tactic.setGoals goals.reverse


theorem test_reverse_goals : (1 = 2 ∧ 3 = 4) ∧ 5 = 6 := by
  constructor
  constructor
  -- case left.left
  -- ⊢ 1 = 2
  -- case left.right
  -- ⊢ 3 = 4
  -- case right
  -- ⊢ 5 = 6

  reverse_goals
  next =>
    guard_target =ₛ 5 = 6
    sorry
  next =>
    guard_target =ₛ 3 = 4
    sorry
  next =>
    guard_target =ₛ 1 = 2
    sorry
```
