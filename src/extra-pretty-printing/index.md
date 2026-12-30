# Extra: Pretty Printing
The pretty printer is what Lean uses to present terms that have been
elaborated to the user. This is done by converting the `Expr`s back into
`Syntax` and then even higher level pretty printing datastructures. This means
Lean does not actually recall the `Syntax` it used to create some `Expr`:
there has to be code that tells it how to do that.
In the big picture, the pretty printer consists of three parts run in the
order they are listed in:

- the **[delaborator](https://github.com/leanprover/lean4/tree/master/src/Lean/PrettyPrinter/Delaborator)**
  this will be our main interest since we can easily extend it with our own code.
  Its job is to turn `Expr` back into `Syntax`.
- the **[parenthesizer](https://github.com/leanprover/lean4/blob/master/src/Lean/PrettyPrinter/Parenthesizer.lean)**
  responsible for adding parenthesis into the `Syntax` tree, where it thinks they would be useful
- the **[formatter](https://github.com/leanprover/lean4/blob/master/src/Lean/PrettyPrinter/Formatter.lean)**
  responsible for turning the parenthesized `Syntax` tree into a `Format` object that contains
  more pretty printing information like explicit whitespaces
