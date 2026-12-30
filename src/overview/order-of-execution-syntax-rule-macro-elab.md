# Order of execution: syntax rule, macro, elab

We have hinted at the flow of execution of these three essential commands here and there, however let's lay it out explicitly. The order of execution follows the following pseudocodey template: `syntax (macro; syntax)* elab`.

Consider the following example.

```lean
import Lean
open Lean Elab Command

syntax (name := xxx) "red" : command
syntax (name := yyy) "green" : command
syntax (name := zzz) "blue" : command

@[macro xxx] def redMacro : Macro := λ stx =>
  match stx with
  | _ => `(green)

@[macro yyy] def greenMacro : Macro := λ stx =>
  match stx with
  | _ => `(blue)

@[command_elab zzz] def blueElab : CommandElab := λ _stx =>
  Lean.logInfo "finally, blue!"

/- info: finally, blue! -/
red
```

The process is as follows:

- match appropriate `syntax` rule (happens to have `name := xxx`) ➤
    apply `@[macro xxx]` ➤

- match appropriate `syntax` rule (happens to have `name := yyy`) ➤
    apply `@[macro yyy]` ➤

- match appropriate `syntax` rule (happens to have `name := zzz`) ➤
    can't find any macros with name `zzz` to apply,
    so apply `@[command_elab zzz]`.  🎉.

The behaviour of syntax sugars (`elab`, `macro`, etc.) can be understood from these first principles.
