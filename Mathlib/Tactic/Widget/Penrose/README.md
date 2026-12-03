# Penrose programs

The modules in this directory define [Penrose](https://penrose.cs.cmu.edu/) programs as string
literals. The diagram widgets in `Mathlib/Tactic/Widget` give these programs to
[ProofWidgets4](https://github.com/leanprover-community/ProofWidgets4), which draws the diagrams
in the infoview:
* Domain programs (`*Dsl`) describe the objects available in a given domain.
* Style programs (`*Sty`) specify how to draw the diagrams of a domain.
* Substance programs (`*Sub`) describe specific diagrams.

We keep these programs in Lean files, not in separate files that a module reads with `include_str`.
The Mathlib cache and Lake track only the Lean sources of a module. After a change to a file that a
module reads with `include_str`, `lake exe cache get` gives the old build outputs of the module, and
`lake build` does not rebuild it. A new Penrose program should also be a string literal in a module
of this directory.

`examples.sub` holds example substance programs for commutative diagrams. No module reads it.
