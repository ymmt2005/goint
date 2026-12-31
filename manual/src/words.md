# Words

These words have a certain meaning in this manual. In brackets is the page that explains more.

| Word | Meaning |
|---|---|
| **Spec** | A `.qnt` file, or several, that describe a system |
| **Module** | A named part of a spec. Commands and lists name modules |
| **Model** | A module with an `init` and a `step`, so that goint can visit its states ([Checking a project](project.md#models)) |
| **Design** | What the spec says about how the system works, in contrast to the code |
| **State** | The values of all variables at one time |
| **Action** | Something that can happen. It says when it is possible, and what it changes |
| **Step** | One action that happened, with its data. It leads from one state to the next |
| **Trace**, **run** | An initial state and steps from there. goint shows a trace for a mistake |
| **Behavior** | A run without an end ([Temporal properties](temporal.md)) |
| **Invariant** | A rule that must be true in every state |
| **Observation** | Something that must be true in some state, to show that the spec can get there |
| **Temporal property** | A rule about whole behaviors, such as "every request gets an answer" ([Temporal properties](temporal.md)) |
| **Fairness** | An assumption that something does not wait for ever ([Temporal properties](temporal.md#fairness)) |
| **Mutant** | A small, deliberate mistake in a spec, to show that a rule notices it ([Mutants](mutants.md)) |
| **Variant** | A worse design, in a module of its own, that must break a rule ([Checking a project](project.md#variants)) |
| **Case** | An input with its answer, for a test of code ([Testing code against a spec](testing-code.md#cases)) |
| **History** | A run that goint chose for a test of code ([Testing code against a spec](testing-code.md#histories)) |
| **Fact** | A small part of a step, such as "one ticket is sold" ([Working with histories](histories.md#facts)) |
| **Refusal** | A call that the code must refuse ([Working with histories](histories.md#what-the-code-must-refuse)) |
| **Answer** | What the code must answer to a call ([Working with histories](histories.md#what-the-code-must-answer)) |
