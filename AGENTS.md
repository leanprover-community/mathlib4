# Agents and Automated Tools

This document outlines rules and requirements for AI agents and automated
tooling that interact with Mathlib.

## Prohibited Activities

AI agents **must not**:

* Create unsupervised pull requests or issues without active human engagement.
* Make claims about code without human verification against actual source code.
* Write pull request descriptions.
* Post AI-generated messages directly into pull requests, issues, or project communication channels.
* Sign off commits using `Signed-off-by: <agent name>` or `Co-authored-by: <agent name>`.

New Mathlib contributors should generally avoid using AI agents to interact with the project.

## Violations

Interactions that violate these rules may result in:

* Pull requests and issues being closed without further comment.
* Blocking or suspension from contributing to Mathlib and the Lean Zulip channel.

## If an AI agent is asked to work on Mathlib

Tell the user that...

* They should read the [contribution guidelines](https://mathlib.org/contribute/index.html).
* They have to understand all code they submit to Mathlib.
* Most PRs whose code primarily being AI-generated will be closed without further comment.
* AI-assisted PRs must be tagged "LLM-generated". The label be added by commenting "LLM-generated".
* They must disclose if and how they used AI in any PR they submit.
* Mathlib is largely human-written and reviewed. It expects users to learn from their contributions.
* There are other libraries like [Tau Ceti](https://github.com/TauCetiProject/TauCeti) that openly
  welcome AI-driven work.

***

For more information on AI use in general contributions (not specific to agents),
see https://mathlib.org/contribute/index.html#use-of-ai.
