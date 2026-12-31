Please see [our contribution guide](https://mathlib.org/contribute/index.html) on our website.

A short summary:

- You may want to subscribe to the `mathlib4` channel on [Zulip](https://leanprover.zulipchat.com/) to introduce yourself and your plan to the community.
  Often you can find community members willing to help you get started and advise you on the fit and
feasibility of your project.
- also note [mathlib's roadmaps](https://github.com/leanprover-community/mathlib4/wiki/Roadmaps)
- To obtain precompiled `olean` files, run `lake exe cache get`. (Skipping this step means the next step will be very slow.)
- To build `mathlib4` run `lake build`.
- To build and run all tests, run `lake test`.
- You can use `lake build Mathlib.Import.Path` to build a particular file, e.g. `lake build Mathlib.Algebra.Group.Defs`.
- If you added a new file, run the following command to update `Mathlib.lean`

  ```shell
  lake exe mk_all
- Heed the [AI policy](https://mathlib.org/contribute/#use-of-ai) on both Github and Zulip
- We have a Code of Conduct: in short, "be nice"
