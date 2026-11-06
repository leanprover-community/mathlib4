# Splitting Large Mathlib Files Safely

This note records a practical workflow for splitting an overlong Mathlib file without silently
increasing import footprints, breaking downstream elaboration, or slowing instance synthesis.

## Guiding principle

A successful split is not merely one in which the daughter files compile. It must preserve the
useful dependency structure of the original file while allowing downstream files to import less.
The important unit of testing is therefore the import graph, not just the edited source files.

Prefer cautious, order-preserving splits. Move coherent blocks whose dependencies are already
available at their original position. Avoid moving later declarations earlier merely because they
fit a topic: doing so can expose instances and declarations to much more code and can cause severe
instance-synthesis slowdowns.

## Before editing

1. Start from a known compiling revision and record the original import block.
2. Identify every declaration and the section, namespace, variables, universe variables, and
   attributes surrounding it.
3. Inspect the direct importers of the source file and record a baseline build.
4. Look for natural contiguous blocks. A split along an existing declaration-order boundary is
   safer than a purely thematic reordering.
5. Check whether proposed daughter files would form an acyclic and reasonably narrow import graph.

Do not use `Mathlib.lean` as an ordinary smoke-test target. It is an expensive aggregator and can
obscure the much faster, more informative targeted tests.

## Constructing daughter files

For an initial conservative split:

- Give the most basal daughter the imports formerly used by the monolith.
- Make later daughters import the narrowest earlier daughter that provides what they need.
- Put each declaration, instance, attribute, and command in exactly one daughter.
- Reproduce necessary section and namespace scaffolding in each daughter.
- Keep file-level and section-level variables initially; remove unused ones only after the split
  compiles.
- Remove empty sections, including sections containing only unused `variable` commands.
- Preserve declaration order wherever possible.
- Keep import blocks alphabetically sorted.
- Update file-level docstrings immediately: they should describe the declarations that remain, not
  the former monolith.
- Keep notation in prose polished as well as technically correct; for example, write `L¹` rather
  than ASCII `L1` in explanatory text while retaining the actual identifier spelling in code.

When moving a block to an existing sibling file, first test the entire block in isolation with only
that sibling's imports. This distinguishes dependencies of the block itself from dependencies it
received accidentally from its old surroundings.

### Adding or removing files

Whenever a Mathlib source file is added or removed, run:

```sh
lake exe mk_all
```

This is mandatory even when all targeted daughter files compile: it refreshes Mathlib's generated
aggregate module lists to reflect the changed set of source files. Inspect and retain the resulting
generated-file changes as part of the split. Run it again if the set of added or removed files
changes later in the work.

### Deprecated module stubs

When the old monolithic module path must remain available, replace it with a small
`deprecated_module` stub importing every daughter file. Such a stub is a compatibility mechanism,
not part of the substantive daughter import graph:

- do not include it when illustrating the useful daughter dependency graph;
- do not minimize away the daughter imports it deliberately aggregates;
- do not give a newly created deprecation-only stub a copyright notice;
- ensure that importing the old path still exposes the complete former API.

## `public import`, exposure, and instances

Mathlib's module system makes the distinction between direct, transitive, and public imports
important.

- Use `public import` when downstream users are intended to receive the imported API.
- A file can compile while failing to export enough information for its downstream users.
- Definitions used in public theorem statements may need their defining modules to remain direct
  public imports for elaboration or definitional transparency downstream.
- Instances are particularly important: moving an instance changes which import closures see it,
  even if no downstream file mentions its name textually.
- Removing `@[expose]` is safe only after checking the declarations in the file and compiling
  downstream users. Files containing only propositions may be candidates, but this is not by
  itself a proof of safety.

A concrete warning is an `EqLocus`-style failure: removing a direct public import can leave the
defining file compiling, while downstream typeclass synthesis or definitional equality fails.
Restoring the public import at the defining module can be the correct fix; adding the same import
only to downstream files may not reproduce the necessary transparency.

## A disciplined `#min_imports` pass

Run import minimization in import-hierarchy order, most basal file first:

1. Compile the file with its current imports.
2. Append `#min_imports` temporarily at the end of the file.
3. Compile again and capture the suggested imports.
4. Compare the complete suggestion with the file's import block.
5. If different, replace the block with the exact suggestion and remove `#min_imports`.
6. Compile the exact suggested block.
7. If it fails, restore the necessary import, report the discrepancy, and stop the pass if that was
   the agreed failure policy.
8. Never leave temporary `#min_imports` commands in committed files.

Useful commands include:

```sh
lake build Mathlib.Some.Module
rg -n '^#min_imports' Mathlib --glob '*.lean'
git diff --check
```

To order a selected set of files by the current import graph:

```sh
printf '%s\n' Mathlib/Foo.lean Mathlib/Bar.lean | python3 scripts/topological_sort.py
```

### Limitations of `#min_imports`

Treat `#min_imports` as a strong suggestion, not a proof.

It can miss:

- imports needed only for custom tactics, such as `Mathlib.Tactic.Group` for the `group` tactic;
- private implementation imports;
- imports needed for downstream transparency or public API behavior;
- imports whose only visible effect is an instance used downstream;
- imports providing simp lemmas that make a proof elaborate in its present form.

We observed all of these patterns. In particular, an exact suggestion can compile locally and
still be globally wrong. Downstream smoke tests are mandatory after every basal import change.

## Testing downstream effects

After each split step:

1. Compile every daughter file.
2. Compile every direct importer of the changed daughters.
3. Compile every file importing one of those direct importers (depth two).
4. For files that formerly imported the monolith, test whether a narrower daughter import works.
5. Change imports only when the exact narrower block compiles.
6. Run `#min_imports` on any downstream file whose imports were repaired.

Depth-two testing is a useful compromise: it catches many lost transitive imports without building
all of Mathlib. A final targeted build should include all daughters, their direct importers, and
their depth-two importers.

If a full `lake build` is explicitly requested, monitor the live target count and stop immediately
at the first reported failure. Large portions of the build may complete rapidly before a narrow
frontier of expensive integration, probability, or aggregate targets proceeds almost sequentially;
slow progress at that stage is not itself an error.

Process failures from the bottom of the import graph upward. Fixing a basal file can resolve many
apparently unrelated downstream targets and avoids adding redundant imports everywhere.

## Diagnosing downstream failures

Different error shapes point to different missing dependencies:

- **Unknown identifier:** locate the declaration's home and import that module directly.
- **Missing typeclass instance:** look for an instance moved to a daughter file; textual search for
  its name is insufficient because instances are normally used anonymously.
- **A `simp` or `simpa` proof stops closing:** identify the missing simp lemma, often in an order,
  neighborhood, or arithmetic daughter.
- **Definitional-equality or metavariable mismatch:** suspect lost exposure or a defining module
  that must remain a direct public import.
- **Unknown tactic:** add the tactic module explicitly; import-minimization tools often do not track
  tactic dependencies correctly.

Use `#find_home! declarationName` when the home of a declaration is unclear. For repeated tests,
place it immediately after the declaration under investigation and remove it afterward.

## Import-footprint checks

Direct-import counts can be misleading. Compare full transitive closures when deciding whether a
split improved modularity. A file with more direct imports may nevertheless have a much smaller
overall footprint because it no longer receives a broad monolithic module.

The import-graph package can generate upstream graphs:

```sh
lake exe graph --to Mathlib.Some.Module /tmp/imports.dot
```

When comparing two modules, record:

- direct imports;
- total transitive Mathlib imports;
- imports unique to each closure;
- whether either module imports the other directly or transitively.

Pay special attention to instances and large algebraic or topological modules in the unique part of
the closure.

## Cleanup after the split

Once the import graph is stable:

- test `open A B C` one namespace at a time and remove redundant opens;
- likewise test each name in `open scoped A B`, including locally scoped commands such as
  `open scoped Classical in`;
- remove unused variables one binder at a time;
- distinguish a genuinely used section variable from a local declaration that shadows it: if a
  proof says `let g := ...`, that local `g` does not use an outer section variable also named `g`;
- remove unused universe declarations, using `Type*` when independent universes are intended;
- combine consecutive compatible variable declarations;
- remove empty sections and extra blank lines left by moved declarations;
- ensure every daughter has an accurate file-level docstring;
- reconsider `@[expose]` only with downstream compilation evidence;
- rerun the hierarchy-ordered import checks;
- run `git diff --check`.

Recall that `{A B : Type*}` gives `A` and `B` independent fresh universe metavariables; it does not
force them into the same universe. Thus replacing unnecessary named file-level universes with
`Type*` is often safe, but declarations that explicitly relate universe levels must be checked
individually.

Variable cleanup must also preserve coherent naming. After deleting unused scaffolding, inspect
families such as `E E' E''`, `E F G`, `X_1 X_2 X_3`, `T T' T''`, and `μ μ' μ''` for gaps or odd
ordering. A surviving `{G' G''}` without `G` may be intentional when corresponding declarations in
a closely related daughter use those binder names. In that case, retain the names and add a short
comment pointing to the relevant sibling file, rather than to a removed monolith. Remember that
renaming implicit binders on public declarations can break callers using named arguments. Reorder
the associated instance assumptions to follow the variable order, and also check nearby docstrings
for stale names left behind by the cleanup.

When reporting daughter sizes, follow the requested metric literally. If the request says “number
of lines,” use the physical `wc -l` count; do not silently substitute code-line counts that exclude
comments or blank lines.

## Final checklist

- [ ] Every declaration occurs in exactly one daughter.
- [ ] Declaration order is preserved except for explicitly justified moves.
- [ ] `lake exe mk_all` was run after every addition or removal of a Mathlib source file.
- [ ] Daughter imports are narrow, public where appropriate, and alphabetized.
- [ ] Every daughter compiles independently.
- [ ] Direct and depth-two downstream importers compile.
- [ ] Narrower replacements for imports of the old monolith were tested, not guessed.
- [ ] Every changed file received a tested `#min_imports` pass.
- [ ] Known false `#min_imports` suggestions were restored and documented.
- [ ] No temporary probes remain.
- [ ] Opens, variables, universes, sections, blank lines, and docstrings were cleaned up.
- [ ] Sequential variable families and their instance assumptions remain logically named and
      ordered; intentional legacy-looking names are explained by reference to a live sibling.
- [ ] A deprecated aggregator stub, if present, imports every daughter and is excluded from the
      substantive import diagram.
- [ ] The final import footprint is smaller or better structured, not merely rearranged.
- [ ] Instance-synthesis performance was considered after each structural step.
