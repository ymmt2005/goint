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

`checksums.txt` in the same release has the SHA-256 checksum of each file:

```bash
curl -fsSLO https://github.com/ymmt2005/goint/releases/latest/download/checksums.txt
sha256sum --ignore-missing -c checksums.txt
```

On macOS, the second command is `shasum -a 256 --ignore-missing -c checksums.txt`.

### Install a certain version

Use the version in place of `latest/download`, as in `https://github.com/ymmt2005/goint/releases/download/v0.1.0/goint_linux_amd64.tar.gz`.
A release never changes after it is published.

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
