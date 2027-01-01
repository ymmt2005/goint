# Installation

## Download the program

Each [release](https://github.com/ymmt2005/goint/releases) has these files:

| System | amd64 (x86-64) | arm64 |
|---|---|---|
| Linux | `goint_linux_amd64.tar.gz` | `goint_linux_arm64.tar.gz` |
| macOS | `goint_darwin_amd64.tar.gz` | `goint_darwin_arm64.tar.gz` |
| Windows | `goint_windows_amd64.zip` | `goint_windows_arm64.zip` |

On **Linux and macOS**, change the name in the first line to the one for your computer:

```bash
FILE=goint_linux_amd64.tar.gz
curl -fsSLO "https://github.com/ymmt2005/goint/releases/latest/download/$FILE"
tar -xzf "$FILE" goint
sudo mkdir -p /usr/local/bin
sudo mv goint /usr/local/bin/
```

On macOS, use `curl` as above and not a browser.
macOS refuses to start a program from a browser if Apple does not know it.

On **Windows**, in PowerShell:

```powershell
Invoke-WebRequest https://github.com/ymmt2005/goint/releases/latest/download/goint_windows_amd64.zip -OutFile goint.zip
Expand-Archive goint.zip -DestinationPath goint
```

Then move `goint.exe` to a directory in your `PATH`.

### Check the download

goint has [immutable releases](https://docs.github.com/en/code-security/supply-chain-security/understanding-your-software-supply-chain/immutable-releases) enabled.
Once a release is out, nobody can change its files or move its tag, not even the owner of the repository.
GitHub also signs a list of the files, an *attestation*.
With the [GitHub CLI](https://cli.github.com) and `gh auth login`, you can check that a file is really from a release of goint, and that nobody changed it on the way:

```bash
gh release verify-asset "$FILE" -R ymmt2005/goint
```

Do this before you unpack the file.
On Windows, the file is `goint.zip` in the example above.

Without the GitHub CLI, compare the file with `checksums.txt`, which has the SHA-256 checksum of each file:

```bash
curl -fsSLO https://github.com/ymmt2005/goint/releases/latest/download/checksums.txt
sha256sum --ignore-missing -c checksums.txt
```

On macOS, the second command is `shasum -a 256 --ignore-missing -c checksums.txt`.
This finds a damaged download.
It says nothing about where the files come from, since the checksums are from the same place.

### Install a certain version

Use the version in place of `latest/download`, as in `https://github.com/ymmt2005/goint/releases/download/v0.4.0/goint_linux_amd64.tar.gz`.
For `gh release verify-asset`, put the version before the file, as in `gh release verify-asset v0.4.0 "$FILE" -R ymmt2005/goint`.
Since releases are immutable, a version always gives you the same files.

## Install with Go

With Go 1.27 or later:

```bash
go install github.com/ymmt2005/goint/cmd/goint@latest
```

## See if it works

```bash
goint --version
```

## Editor

goint has no editor plugin of its own.
The [plugins of Quint](https://quint.sh/docs/getting-started) work, since the files are the same.
