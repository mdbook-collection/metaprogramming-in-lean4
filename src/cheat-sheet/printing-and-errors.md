# Printing and errors

* Print a "permanent" message in normal usage:

  `Lean.logInfo f!"Hi, I will print\n{Syntax}"`
* Print a message while debugging:

  `dbg_trace f!"1) goal: {Syntax_that_will_be_interpreted}"`.
* Throw an error: `Lean.Meta.throwTacticEx name mvar message_data`
  where `name : Lean.Name` is the name of a tactic and `mvar` contains error data.

  Use as `Lean.Meta.throwTacticEx `tac goal (m!"unable to find matching hypothesis of type ({goal_type})")`
  where the `m!` formatting builds a `MessageData` for better printing of terms

TODO: Add?
* Lean.LocalContext.forM
* Lean.LocalContext.findDeclM?
