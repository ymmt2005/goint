# Running in CI

## GitHub Actions

```yaml
name: Specs

on:
  push:
    branches: [main]
  pull_request:

permissions:
  contents: read

jobs:
  specs:
    runs-on: ubuntu-latest
    env:
      GOINT_VERSION: v0.3.1
    steps:
      - uses: actions/checkout@v7
      - name: Install goint
        env:
          GH_TOKEN: ${{ github.token }}
        run: |
          cd "$RUNNER_TEMP"
          gh release download "$GOINT_VERSION" -R ymmt2005/goint -p goint_linux_amd64.tar.gz
          gh release verify-asset "$GOINT_VERSION" goint_linux_amd64.tar.gz -R ymmt2005/goint
          sudo tar -xzf goint_linux_amd64.tar.gz -C /usr/local/bin goint
      - run: goint check ./...
      - run: goint generate -check ./...
```

Leave out the last line if no `goint.yaml` has `testdata`.

- **Use a certain version**, and not the latest one.
  Then a new version of goint never changes the result of an old commit.
  The files of a version cannot change either, since goint has [immutable releases](installation.md#check-the-download).
- **`verify-asset`** checks with [GitHub's signature](installation.md#check-the-download) that the file is really from that release, and fails the job otherwise.
- **There is nothing to cache.** The program is a few megabytes, and needs nothing else.

In any other CI, the same commands do it.

## Exit codes

A script can rely on these:

| Command | 0 | 1 | 2 | 3 |
|---|---|---|---|---|
| `check` | All is as it must be | Something is not | No answer | |
| `verify` | The rules hold | A rule is broken | No answer | Stopped at a limit |
| `run` | Found nothing | A rule is broken | No answer | |
| `test` | All tests pass | A test fails | No answer | |
| `typecheck` | No mistake | A mistake in a spec | No answer | |
| `generate` | All files are written, or up to date with `-check` | One is not | No answer | |

"No answer" is for wrong arguments and missing files.
For `verify` and `run`, it is also for a mistake in the spec, and for `verify` also for a temporal property that is too large.
For `test`, it is for a mistake that goint finds before it runs a test, such as a wrong name or type. A test that cannot run since a constant has no value, or that runs into a mistake, such as a division by zero, fails.
`check` gives 2 for a mistake in a `goint.yaml`, in the syntax of a spec next to it, or in the form of a mutant in one. With `DIR/...`, it also gives 2 for the form of a mutant in any other directory there, and for the syntax of a file that no list uses. It gives 1 for the others: the syntax of a file that a spec of the list imports from another directory, a wrong name or type, a mistake that shows in a state, and a temporal property that is too large.
So a script that expects a violation does not take a typing mistake for one.

## Before each commit

`goint typecheck` only looks for mistakes in syntax, names, types and effects, and in the form of [mutants](mutants.md).
It takes milliseconds, also for a library without an `init`.
As `.git/hooks/pre-commit`, which must be executable (`chmod +x`):

```sh
#!/bin/sh
git diff --cached --name-only --diff-filter=ACM -z -- '*.qnt' | xargs -0 -r goint typecheck --
```

It looks at the files on the disk, also if you staged an older version.

Each mistake is a line that starts with its place, so editors can jump there:

<!-- in problems, exit code 1 -->
```console
$ goint typecheck typo.qnt
typo.qnt:4:25: [QNT404] Name 'sould' not found
```
