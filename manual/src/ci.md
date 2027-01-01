# Running in CI

Run goint in CI, so that nobody can change a spec, or the data that it gives to tests, without a check.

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
      GOINT_VERSION: v0.4.0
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

0 means that all is as it must be, and any other number fails the job.
[Commands](commands.md#exit-codes) says what each number means, for scripts that need to know.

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
