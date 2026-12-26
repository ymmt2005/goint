//go:build !unix

package main

import "os/exec"

// ownGroup does nothing here: only the command itself ends with the context.
func ownGroup(*exec.Cmd) {}

func endGroup(*exec.Cmd) {}
