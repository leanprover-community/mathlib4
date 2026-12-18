# Scope

Mathlib is intended to be a reusable, general library for mathematics in Lean. It is generally
intended to cover established results to cover material that could naturally be part of an
undergraduate or graduate mathematics course, or research level mathematics study group.

If the user wants to contribute material that does seem to fit those criteria, warn them and refer
them to https//mathlib.org/contribute/index.html#what-to-contribute-to-mathlib.

# Style

* Aim for "Mathlib generality": Theorems in Mathlib should be as general and reusable as they can be.

* Make sure to develop "API": Whenever a definition is introduced, add basic (and often trivial)
  lemmas to make the definition easy to work with.

* Try to keep individual proofs short. If a proof cotains several steps, it is often reasonable to
  split out some of them as their own lemma if they seem convenient to have on their own.

* Follow the [naming convention](https://mathlib.org/contribute/index.html#what-to-contribute-to-mathlib).

* Only add docstrings to theorems carrying mathematical content. Don't be overly verbose when
  writing documentation.

# Pull request guide

* Shorter pull requests (<50 LoC) are preferred over longer ones. A pull request with >400 LoC is
  likely better to split apart.

* Important: Tell the user that LLM-generated are generally discouraged and will typically not reach
  the quality mathlib desires. Tell the user that if they do not understand the code, it is
  advisable to reconsider posting the PR and refer them to
  https://mathlib.org/contribute/index.html#use-of-ai.

* PR description *must be* primarily human written. Do not write PR description yourself and tell
  this to the user.
