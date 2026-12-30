# Metaprogramming in Lean 4

An independent [mdBook edition](src/SUMMARY.md) of the book by Arthur Paulino,
Damiano Testa, Edward Ayers, Evgenia Karunus, Henrik Böving, Jannis Limperg,
Siddhartha Gadgil and Siddharth Bhat.

## Read locally

Install mdBook 0.5 and run this command in the book directory.

```sh
mdbook serve --dest-dir "$(mktemp -d)"
```

All chapters and figures are included. The Lean examples are static code
blocks. Reading the book does not require a Lean installation.

## Source and changes

Adapted from [leanprover-community/lean4-metaprogramming-book at 18a66e4](https://github.com/leanprover-community/lean4-metaprogramming-book/tree/18a66e4be88057e930dc7c0cc65da9d0a1d99fb2)
under the [Apache License 2.0](LICENSE). The collection splits the main
and extra chapters into sections, updates links, bundles the four Overview
diagrams, and groups each set of solutions with its Lean imports.
The [collection export instructions](https://github.com/mdbook-collection/mdbook-collection#metaprogramming-in-lean-4)
describe how to regenerate the Markdown from Lean.
