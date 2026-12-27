#!/bin/sh
# Prints the licenses of what is in the program besides goint: the standard library of Go, and the modules. They ask to be there in each copy.
set -eu

show() {
	echo "== $1"
	echo
	cat "$2"
	echo
}

show "Go" "$(go env GOROOT)/LICENSE"
# A system can need a module that others do not.
modules=$(for os in linux windows darwin; do
	GOOS=$os go list -deps -f '{{with .Module}}{{if not .Main}}{{.Path}} {{.Version}} {{.Dir}}{{end}}{{end}}' ./cmd/goint || exit 1
done)
echo "$modules" | sort -u | while read -r path version dir; do
	test -f "$dir/LICENSE" || { echo "$path has no file LICENSE" >&2; exit 1; }
	show "$path $version" "$dir/LICENSE"
done
