# Defining our AST

We begin by defining our atomic literal value.

```lean
import Lean

open Lean Elab Meta

inductive IMPLit
  | nat  : Nat  → IMPLit
  | bool : Bool → IMPLit
deriving DecidableEq
```

This is our only unary operator

```lean
inductive IMPUnOp
  | not
```

These are our binary operations.

```lean
inductive IMPBinOp
  | and | add | less
```

Now we define the expressions that we want to handle.

```lean
inductive IMPExpr
  | lit : IMPLit → IMPExpr
  | var : String → IMPExpr
  | un  : IMPUnOp → IMPExpr → IMPExpr
  | bin : IMPBinOp → IMPExpr → IMPExpr → IMPExpr
```

And finally the commands of our language. Let's follow the book and say that
"each piece of a program is also a program":

```lean
inductive IMPProgram
  | Skip   : IMPProgram
  | Assign : String → IMPExpr → IMPProgram
  | Seq    : IMPProgram → IMPProgram → IMPProgram
  | If     : IMPExpr → IMPProgram → IMPProgram → IMPProgram
  | While  : IMPExpr → IMPProgram → IMPProgram
```
