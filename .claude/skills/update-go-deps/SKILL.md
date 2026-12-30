---
name: update-go-deps
description: Update the Go modules that goint uses, after a review of their changes. Use whenever the user asks to update Go modules or go.mod, to update go-yaml, or to look for outdated or vulnerable modules.
---

# Update the Go modules

First read `.claude/dependency-updates.md`. Its rules hold here.

goint has very few modules on purpose, and each of them is in the released program. An update must not bring another module without a decision of the user.

## Find

```bash
go list -m -u all
```

This does not show a new major version, which has another path. Look at the releases on GitHub for one, and tell the user, but do not update to it here.

Look at the `go` line of the new version. If it is higher than ours, everyone who uses goint would need a newer Go. Then keep the old version and report it: the skill `update-go` decides about that.

This shows the known vulnerabilities of a version, or `{}`. Ask for the old and for the new one:

```bash
curl -fsS https://api.osv.dev/v1/query -d '{"package": {"ecosystem": "Go", "name": "MODULE"}, "version": "1.2.3"}'
```

## Review

Compare the tags as the rules say. The module proxy could have something else than the tag, so compare it, too. This must show nothing but `.git` and what a module leaves out, such as nested modules:

```bash
git -C "$dir" checkout -q VERSION
diff -r "$dir" "$(go mod download -json MODULE@VERSION | jq -r .Dir)"
```

For Go, look also at `init`, `os/exec`, `net`, `unsafe`, cgo, assembly and `go:linkname`.

`github.com/goccy/go-yaml` reads `goint.yaml`. Read its release notes for changes in what it accepts and in its messages, since the errors of goint contain them.

## Change

```bash
go get MODULE@VERSION
go mod tidy
git diff go.mod go.sum
```

If a module is new in `go.sum`, stop and ask the user.

## Test

Run the tests of the shared rules, and this:

```bash
sh scripts/third-party-licenses.sh > /dev/null    # each module needs a file LICENSE for the release
```

If a message has changed, look at whether it is still a good one before changing the test.
