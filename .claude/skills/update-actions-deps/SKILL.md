---
name: update-actions-deps
description: Update the GitHub Actions in the workflows and the tools that they use (aqua and its registry, mdBook, lychee, GoReleaser), after a review of their changes. Use whenever the user asks to update actions, aqua.yaml, mdBook, lychee or GoReleaser, or to check how actions are pinned.
---

# Update the GitHub Actions and the tools of the workflows

First read `.claude/dependency-updates.md`. Its rules hold here.

## Find

```bash
grep -rhoE 'uses: .*' .github/workflows | sort | uniq -c
grep -rnE 'aqua_version|^ +version: v' .github/workflows
cat aqua.yaml proofs/aqua.yaml
```

| What | Where | Releases |
|---|---|---|
| Actions | `uses:` in the workflows | their own repositories |
| aqua | `aqua_version` in `manual.yaml` and `test.yaml` | `aquaproj/aqua` |
| The registry of aqua | `ref` in `aqua.yaml` | `aquaproj/aqua-registry` |
| mdBook, lychee | `aqua.yaml` | `rust-lang/mdBook`, `lycheeverse/lychee`: only the tags `lychee-v...` |
| Lean | `proofs/aqua.yaml`: `proofs/README.md` says how to install it and check the proofs | `leanprover/lean4` |
| GoReleaser | `version` in `release.yaml`, at each use of its action | `goreleaser/goreleaser` |

The version of Quint in `quint.yaml` is not for this skill. The workflow always takes the newest one.

## Actions

Each action has the full commit and the version: `owner/repo@COMMIT # vX.Y.Z`. This is so for the actions of GitHub, too. The same action has the same version everywhere.

```bash
gh api repos/OWNER/REPO/commits/TAG --jq .sha
```

Do this for the old version as well. If it is not the commit in our workflows, somebody has moved the tag: stop and tell the user.

What an action runs is under `runs:` in its `action.yml` or `action.yaml`. Start there, and then read the diff of everything but `dist`:

```bash
git -C "$dir" diff OLD NEW -- . ':(exclude,glob)**/dist/**'
```

- **`using: composite`**, such as `aquaproj/aqua-installer`: it runs its steps, the scripts that they call, and other actions. If the commit of another action changes there, review that action between the two commits in the same way.
- **`using: node...`**: it runs the files in `main`, `pre` and `post`, usually in `dist`, and not its source. So read the diff of `dist`, too, and look for what the source and the updated packages do not explain. Look at its size first, since it can be one line of a megabyte:

```bash
git -C "$dir" diff OLD NEW -- ':(glob)**/dist/**' ':!*.map' | wc
```

If it is too large to read, this prints what is around the words that matter most:

```bash
for v in OLD NEW; do
  git -C "$dir" grep -ahoE 'https?://[A-Za-z0-9.-]+|.{0,60}(process\.env|child_process|getExecOutput|exec(File|Sync)?\(|spawn|bash|eval\(|new Function|Buffer\.from\(|base64|atob\(|fetch\(|ACTIONS_(RUNTIME|ID_TOKEN)).{0,60}' "$v" -- ':(glob)**/dist/**' ':!*.map' | sort -u > "$dir/$v.txt"
done
diff "$dir/OLD.txt" "$dir/NEW.txt"
```

An empty result does not mean that nothing has changed. Say in the report that `dist` was only searched.

What an action could do here:

- `release.yaml` may write to the repository. Whatever runs there could change the program that people download, so review `actions/checkout`, `actions/setup-go` and GoReleaser with its action the most carefully.
- `manual.yaml` publishes the site when `release.yaml` calls it.
- `tj-actions/changed-files` in `test.yaml` decides which tests run, so a wrong answer lets a bug through. In March 2025 somebody took it over and moved its tags to code that wrote secrets into the log. Its job may only read pull requests, and has to stay like that.
- `actions/cache` and `actions/setup-go` keep files between runs. `release.yaml` sets `cache: false` so that none of them gets into a release. Keep that.

For a new major version, read the notes of each major version between, and compare the inputs and outputs that we use with the new `action.yml`. `manual/src/ci.md` has an example for users with the major version only. Change it when the major version changes.

## Tools

Their diffs are mostly too large to read as a whole. The shared rules say what to read then. The registry of aqua needs no review of its diff, but the check below.

After changing an `aqua.yaml`, run this in its folder. The checksums are what makes the versions safe, so only those of the updated packages and of the registry may change. The names there have the repository of each program. It must stay the same, since the registry could point to another one:

```bash
aqua update-checksum --prune
git diff aqua-checksums.json
```

## Test

`actionlint` checks the workflows, if it runs on this machine. It must say nothing that it does not say on `origin/main`.

After `aqua install`, run the steps of `manual.yaml` for mdBook and lychee.

Each action must have a commit and a version. This prints those that do not:

```bash
grep -rn 'uses:' .github/workflows | grep -vE '@[0-9a-f]{40} # v[0-9]'
```

After an update of `tj-actions/changed-files`, `test`, `static` and `race` must have run in the pull request, since `test.yaml` counts as code. If they were skipped, the new version gives a wrong answer, although all checks are green.

The pull request runs `test.yaml` and `manual.yaml`, and builds a release without publishing it if `release.yaml` has changed. It does not run the rest:

- `quint.yaml` and `dependencies.yaml`: after the push, ask the user whether to start them by hand on the branch. The first can take up to an hour. The second opens the issue of the month if there is none.
- The steps of `release.yaml` and `manual.yaml` that publish something run only with the next release. Say so in the pull request.
