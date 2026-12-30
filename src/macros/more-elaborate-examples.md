# More elaborate examples
## Binders 2.0
As promised in the syntax chapter here is Binders 2.0. We'll start by
reintroducing our theory of sets:

```lean
def Set (α : Type u) := α → Prop
def Set.mem (X : Set α) (x : α) : Prop := X x

-- Integrate into the already existing typeclass for membership notation
instance : Membership α (Set α) where
  mem := Set.mem

def Set.empty : Set α := λ _ => False

-- the basic "all elements such that" function for the notation
def setOf {α : Type} (p : α → Prop) : Set α := p
```

The goal for this section will be to allow for both `{x : X | p x}`
and `{x ∈ X, p x}` notations. In principle there are two ways to do this:
1. Define a syntax and macro for each way to bind a variable we might think of
2. Define a syntax category of binders that we could reuse across other
   binder constructs such as `Σ` or `Π` as well and implement macros for
   the `{ | }` case

In this section we will use approach 2 because it is more easily reusable.

```lean
declare_syntax_cat binder_construct
syntax "{" binder_construct "|" term "}" : term
```

Now let's define the two binders constructs we are interested in:

```lean
syntax ident " : " term : binder_construct
syntax ident " ∈ " term : binder_construct
```

And finally the macros to expand our syntax:

```lean
macro_rules
  | `({ $var:ident : $ty:term | $body:term }) => `(setOf (fun ($var : $ty) => $body))
  | `({ $var:ident ∈ $s:term | $body:term }) => `(setOf (fun $var => $var ∈ $s ∧ $body))

-- Old examples with better syntax:
/- info: setOf fun x => x ≤ 1 : Set Nat -/
#check { x : Nat | x ≤ 1 }

example : 1 ∈ { y : Nat | y ≤ 1 } := by simp[Membership.mem, Set.mem, setOf]
example : 2 ∈ { y : Nat | y ≤ 3 ∧ 1 ≤ y } := by simp[Membership.mem, Set.mem, setOf]

-- New examples:
def oneSet : Set Nat := λ x => x = 1

/- info: setOf fun x => x ∈ oneSet ∧ 10 ≤ x : Set Nat -/
#check { x ∈ oneSet | 10 ≤ x }

example : ∀ x, ¬(x ∈ { y ∈ oneSet | y ≠ 1 }) := by
  intro x h

  -- h : x ∈ setOf fun y => y ∈ oneSet ∧ y ≠ 1
  guard_hyp h :ₛ x ∈ setOf fun y => y ∈ oneSet ∧ y ≠ 1

  -- ⊢ False
  guard_target =ₛ False

  cases h
  -- : x ∈ oneSet
  -- : x ≠ 1
  contradiction
```
