# Penrose programs

The modules in this directory define [Penrose](https://penrose.cs.cmu.edu/) programs as string
literals. The diagram widgets in `Mathlib/Tactic/Widget` give these programs to
[ProofWidgets4](https://github.com/leanprover-community/ProofWidgets4), which draws the diagrams
in the infoview:
* Domain programs (`*Dsl`) describe the objects available in a given domain.
* Style programs (`*Sty`) specify how to draw the diagrams of a domain.
* Substance programs (`*Sub`) describe specific diagrams.

We define these programs in Lean files because the Mathlib cache and Lake track only the Lean
sources of a module. A module can read a separate file with `include_str`, but after a change to
that file, `lake exe cache get` gives the old build outputs of the module, and `lake build` does not
rebuild it. A new Penrose program should also be a string literal in a module of this directory.

`examples.sub` holds example substance programs for commutative diagrams. No module reads it.
