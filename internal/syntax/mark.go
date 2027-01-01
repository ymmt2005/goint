package syntax

import (
	"regexp"
	"strings"
)

// These begin the name of a definition in front of an expression that stands for a comment with //goint:refuses or //goint:answer. Its name has a number that is unique in its file. No spec can use such a name.
const (
	RefusesMark = "goint_r"
	AnswerMark  = "goint_a"
)

// Loose begins the number of a mark around the code that a mutant changes. If it has no place there any more, it means nothing.
const Loose = "0"

// IsLoose reports whether a mark is a loose one.
func IsLoose(name string) bool {
	return MarkOf(name) != "" && strings.HasPrefix(name[len(RefusesMark):], Loose)
}

var mark = regexp.MustCompile(`^(goint_[ra])[0-9]+$`)

// MarkOf returns the kind of a mark from the name of a definition, or an empty string.
func MarkOf(name string) string {
	if m := mark.FindStringSubmatch(name); m != nil {
		return m[1]
	}
	return ""
}
