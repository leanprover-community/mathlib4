# Code-quality instructions

## Lean proof style

- Avoid `change` in proofs where possible. If there is no obvious way of avoiding it, it may be
  necessary to add in a missing API `rfl`-lemma somewhere.
- Avoid `by exact` where possible -- just give the term. Similarly, instead of `by exact_mod_cast`
  use `mod_cast`.
- Give an explicit type when using `have`, unless the type is very unwieldy
  (more than two lines long), or is obvious at a glance from the proof.
- Avoid `congrArg` where possible. Prefer `split_ifs`, or unfolding the relevant
  definition followed by `simp` or `simp_rw`, when these give a simpler proof. The `congr()` tactic
  is also helpful.
- Try to use `grind` to finish proofs where appropriate.
- Always leave a blank line after each definition or proof.
- Don't break lines prematurely; prefer using the full 100-character line width.

## Definitions, APIs, and lemma placement

- Place lemmas in the file appropriate to their mathematical content, rather
  than leaving general facts beside a particular application.
- Make reusable API lemmas non-private; reserve private declarations for
  implementation details.
- Factor out useful definitions and matching API lemmas to systematize repeated
  computations.

## Editing and verification

- Reread the current files before making changes. The user may have edited or
  golfed them since the previous turn; preserve those changes.
- Keep changes within the requested scope. Do not modify unrelated proofs as
  part of a refactor or revert (this takes precedence over the other style guidelines here).
- When reverting a change, restore the relevant previous state without undoing
  unrelated work.
- Compile the affected files and relevant downstream results before reporting
  completion. Check that the build actually finishes successfully; do not
  assume recompilation will resolve a reported source error.
