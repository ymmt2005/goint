Each line is a skill of Claude Code that opens a pull request. Run them in a clone of this repository, in this order, and merge each pull request before starting the next skill. So the later updates are tested with the new Go.

- [ ] Go: `claude /update-go`
- [ ] Go modules: `claude /update-go-deps`
- [ ] GitHub Actions, and the tools that the workflows use: `claude /update-actions-deps`

The rules for choosing and reviewing a release are in `.claude/dependency-updates.md`.

If something stays on an old version, write a comment with both versions and the reason. Otherwise nobody can tell later whether there was no update, or whether it was put off.

Quint is not in this list. The workflow "Newest Quint" looks for a new release every week.

Close this issue when each box is ticked, or when what is left has its own issue.
