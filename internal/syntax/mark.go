package syntax

import "regexp"

// A mark is a definition in front of an expression that goint has made of a comment with //goint:refuses or //goint:answer. Its name has a number that is unique in its file. No spec can use such a name.
const (
	RefusesMark = "goint_r"
	AnswerMark  = "goint_a"
)

var mark = regexp.MustCompile(`^(goint_[ra])[0-9]+$`)

// MarkOf returns the kind of a mark from the name of a definition, or an empty string.
func MarkOf(name string) string {
	if m := mark.FindStringSubmatch(name); m != nil {
		return m[1]
	}
	return ""
}
