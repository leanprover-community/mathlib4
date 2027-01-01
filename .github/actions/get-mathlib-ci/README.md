# get-mathlib-ci

This action is the source of truth for how workflows in this repository check out
`leanprover-community/mathlib-ci`.

## Policy

Any workflow that needs `mathlib-ci` should use this action instead of writing its
own `actions/checkout` block for `leanprover-community/mathlib-ci`.

The default `ref` in [`action.yml`](./action.yml) is the single canonical pinned
`mathlib-ci` commit for this repository. This is auto-updated regularly by the
[`update_dependencies.yml` workflow](../../workflows/update_dependencies.yml).

## Why

- Keep the pinned `mathlib-ci` ref in one place.
- Avoid drift and copy/paste mistakes across many workflows.
- Make ref bumps a one-file update.

## Usage

In workflows, check out this repository's actions from the running workflow commit,
then use the local action:

```yaml
- name: Checkout local actions
  uses: actions/checkout@9c091bb21b7c1c1d1991bb908d89e4e9dddfe3e0 # v7.0.0
  with:
    ref: ${{ github.workflow_sha }}
    fetch-depth: 1
    sparse-checkout: .github/actions
    path: workflow-actions

- name: Get mathlib-ci
  uses: ./workflow-actions/.github/actions/get-mathlib-ci
```

Override the ref only when needed:

```yaml
- name: Get mathlib-ci
  uses: ./workflow-actions/.github/actions/get-mathlib-ci
  with:
    ref: master
```

## Composite actions from `mathlib-ci`

Use a `mathlib-ci` composite action from the checkout, so that it follows the pinned ref:

```yaml
- name: Get mathlib-ci
  uses: ./workflow-actions/.github/actions/get-mathlib-ci

- name: Validate lake-manifest.json
  uses: ./ci-tools/.github/actions/validate-lake-manifest
```

Don't write `uses: leanprover-community/mathlib-ci/.github/actions/<name>@<sha>`.
`update_dependencies.yml` can't bump a ref in a workflow file: its GitHub App has
no `workflows` permission. Such a pin then falls behind `mathlib-ci` until someone
bumps it by hand.

The exceptions are the two actions that mint credentials,
`azure-create-github-app-token` and `mint-s3-credentials`. These are pinned in the
workflow files and bumped by hand after review, every use of one action to the
same SHA. The
[`validate_mathlib_ci_paths.yml` workflow](../../workflows/validate_mathlib_ci_paths.yml)
lists them. It fails on a pin to any other `mathlib-ci` action, on either of these
two used from the checkout, and on two different SHAs for one of them.

## Outputs

This action also exposes values that later workflow steps can reuse:

- `ref`: the effective `mathlib-ci` ref that was checked out. If the workflow did
  not pass `with.ref`, this is the action's default pinned commit.
- `path`: the checkout path used for `mathlib-ci`.
- `scripts_dir`: the absolute path to the checked out `scripts` directory.

The action also exports these environment variables for subsequent steps:

- `CI_CHECKOUT_PATH`: the absolute path to the checked out `mathlib-ci` repository.
- `CI_SCRIPTS_DIR`: the absolute path to the checked out `mathlib-ci/scripts` directory.

If a workflow needs to refer to the exact resolved `mathlib-ci` ref later, use the
action output instead of duplicating the pinned SHA in the workflow:

```yaml
- name: Get mathlib-ci
  id: get_mathlib_ci
  uses: ./workflow-actions/.github/actions/get-mathlib-ci

- name: Use resolved ref
  run: |
    echo "Resolved ref: ${{ steps.get_mathlib_ci.outputs.ref }}"
    echo "Scripts dir: ${{ steps.get_mathlib_ci.outputs.scripts_dir }}"
```
