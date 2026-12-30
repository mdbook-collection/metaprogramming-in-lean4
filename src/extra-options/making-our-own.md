# Making our own
Declaring our own option is quite easy as well. The Lean compiler provides
a macro `register_option` for this. Let's see it in action:

```lean
register_option book.myGreeting : String := {
  defValue := "Hello World"
  descr := "just a friendly greeting"
}
```

However, we cannot just use an option that we just declared in the same file
it was declared in because of initialization restrictions.
