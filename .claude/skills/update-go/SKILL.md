---
name: update-go
description: Update the version of Go that goint needs, and the one that CI and the releases use. Use whenever the user asks to update Go, to support a new release of Go, or to change the go or toolchain line of go.mod.
---

# Update Go

First read `.claude/dependency-updates.md`. Its rules hold here.

## What there is

- **The `go` line of `go.mod`** is the oldest Go for people who install goint with Go or import `mbt`.
- **The `toolchain` line of `go.mod`** is the exact Go of CI and of the released programs. It does not matter to people who import `mbt`. Without it, `actions/setup-go` takes the patch release that the runner happens to have, which can be a week behind.

## The rule

goint supports what the Go project supports: the newest minor version and the one before. But it needs Go 1.27 or later, since `encoding/json/v2` is only an experiment in Go 1.26. A new minor version counts when its first release is old enough.

- The `toolchain` line is the newest patch release of the newest minor version.
- The `go` line is the minor version before the newest, but at least 1.27.

| Newest minor version | `go` line | `toolchain` line |
|---|---|---|
| 1.27 | 1.27 | 1.27.P |
| 1.28 | 1.27 | 1.28.P |
| 1.29 | 1.28 | 1.29.P |

Never lower one of them, and do not raise the `go` line above this rule only because goint could use something new. Raising it takes something away from users, so ask the user first, and say it in the notes of the next release.

## Find the releases

```bash
curl -fsS 'https://go.dev/dl/?mode=json' | jq -r '.[].version'
curl -fsS https://go.dev/doc/devel/release | tr -s ' \t\n' ' ' | grep -oE 'go1\.[0-9]+(\.[0-9]+)? \(released [0-9-]+\)' | sort -uV | tail
grep -E '^(go|toolchain) ' go.mod
```

The page has only days. Count the age from the end of the day in UTC.

## Review

The source of Go is too large to review, and the `go` command checks what it downloads against the checksum database. Read the notes instead: https://go.dev/doc/go1.N for a new minor version, and the history of releases for the patches. Look for changes in `go vet`, `gofmt`, `encoding/json/v2`, the garbage collector and the memory limit, since goint depends on them. `go list -deps ./cmd/goint` shows whether a vulnerability is in a package that goint uses.

## Change

```bash
go mod edit -toolchain=go1.N.P
go mod edit -go=1.M               # only if the user has decided to
go mod tidy
```

If the `go` line changes, these say it too: `README.md`, `manual/src/installation.md`, `manual/src/go.md`, the modules that `mbt/gotest_test.go` writes, and each `go.mod` in `oss/` that has an older one. Notes of old releases stay as they are.

`go-version-file: go.mod` in the workflows takes the `toolchain` line. Look in the log of the pull request at the version that `actions/setup-go` has installed.

## Test

Run the tests of the shared rules. `go version` must show the new one there.

If the `go` line has an older minor version than the `toolchain` line, CI does not test with it. So run the tests with its newest patch release, too:

```bash
GOTOOLCHAIN=go1.M.P go test ./...
```

A new Go can change the speed. For a new minor version, compare goint built with both. Without `GOTOOLCHAIN`, `go` would take the new one for both.

```bash
GOTOOLCHAIN=go1.OLD.P go build -o DIR/old ./cmd/goint
GOTOOLCHAIN=go1.N.P go build -o DIR/new ./cmd/goint
go version DIR/old DIR/new
time DIR/old verify benchmark/two_phase.qnt --main=two_phase_8    # some times each, and with DIR/new, too
GOTOOLCHAIN=go1.N.P go run ./benchmark -against DIR/old           # only for temporal properties, and not on Windows
```

If the `go` line is too new for the old Go, build the old one from `origin/main`. Put the result into the pull request.
