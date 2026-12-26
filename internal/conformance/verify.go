package conformance

import "regexp"

// Verify is what quint verify with TLC gives for VerifyCalls.
type Verify struct {
	// Quint is the version of Quint.
	Quint string `json:"quint"`
	// Flags are the flags of quint verify, without the dashes.
	Flags []string `json:"flags"`
	// Calls has the result of each call, by its arguments with a space between them.
	Calls map[string]Outcome `json:"calls"`
}

// Outcome is the result of a call.
type Outcome struct {
	OK bool `json:"ok"`
	// Status is the word in brackets that starts the result, or empty if the call failed before the search.
	Status string `json:"status,omitempty"`
	// States is the number of different states, or 0 if the search did not visit all.
	States int `json:"states,omitempty"`
	// Missing are the observations that no state reaches.
	Missing string `json:"missing,omitempty"`
}

var status = regexp.MustCompile(`(?m)^\[(ok|violation|observed|not observed|failure|incomplete)\]`)

// StatusOf finds the status in the output of either program.
func StatusOf(output string) string {
	if m := status.FindStringSubmatch(output); m != nil {
		return m[1]
	}
	return ""
}

// VerifyCalls are the arguments after the file verify.qnt.
var VerifyCalls = [][]string{
	{},
	{"--main=counter"},
	{"--main", "counter", "--invariant", "positive"},
	{"--main=counter", "--invariant=even"},
	{"--main=counter", "--invariant=n < 9"},
	{"--main=counter", "--invariant=positive, n < 9"},
	{"--main=counter", "--invariant=positive, small"},
	{"--main=counter", "--invariant=positive, Set(1, 2).contains(n) or n >= 0"},
	{"--main=counter", "--invariant=positive and small"},
	{"--main=counter", "--invariant=(n < 9 or n > 1) and n >= 0, (n < 9)"},
	{"--main=counter", "--invariant=(n < 9 or n > 1) and n >= 0, (n < 3)"},
	{"--main=counter", "--invariant=positive,"},
	{"--main=counter", "--invariant="},
	{"--main=counter", "--invariants"},
	{"--main=counter", "--invariants", ""},
	{"--main=counter", "--invariant=positive, // the first (, one\n small"},
	{"--main=counter", "--invariant=true"},
	{"--main=counter", "--invariants", "positive", "small"},
	{"--main=counter", "--invariants", "positive", "n < 9"},
	{"--main=counter", "--invariants", "positive, n < 9"},
	{"--main=counter", "--invariants", "positive, small"},
	{"--main=counter", "--invariant=positive", "--invariants", "small"},
	{"--main=counter", "--invariant=positive", "--invariant=small"},
	{"--main=counter", "--invariant=positive", "--search-observations"},
	{"--main=counter", "--no-invariant"},
	{"--main=counter", "--no-invariant", "--invariant=small"},
	{"--main=counter", "--no-invariant", "--observation=two"},
	{"--main=counter", "--no-invariant", "--observation=nine"},
	{"--main=counter", "--no-invariant", "--observation=nine", "--observation=n == 1"},
	{"--main=counter", "--no-invariant", "--observation=n == 7"},
	{"--main=counter", "--observation=nine"},
	{"--main=counter", "--observation=two"},
	{"--main=counter", "--invariant=positive", "--observation=two", "--search-observations"},
	{"--main=counter", "--step=toTwo"},
	{"--main=counter", "--step=never"},
	{"--main=counter", "--step=stay"},
	{"--main=counter", "--init=from(2)", "--step=toTwo"},
	{"--main=counter", "--init=from(3)", "--step=stay"},
	{"--main=counter", "--step=any { toTwo, stay }"},
	{"--main=counter", "--step=1 > 2"},
	{"--main=counter", "--step=small"},
	{"--main=counter", "--step=nothing"},
	{"--main=counter", "--invariant=positive", "--max-steps=1"},
	{"--main=counter", "--invariant=nothing"},
	{"--main=counter", "--observation=nothing"},
	{"--main=counter", "--invariant=n + 1"},
	{"--main=counter", "--invariant=n > "},
	{"--main=counter", "--nothing"},
	{"--main=nothing"},
	{"--main=plain"},
	{"--main=plain", "--no-invariant"},
	{"--main=instance"},
	{"--main=instance", "--invariant=n < 9", "--search-observations"},
	{"--main=prefixed"},
	{"--main=prefixed", "--invariant=b::below"},
	{"--main=two_instances"},
	{"--main=two_instances", "--search-observations"},
	{"--main=member"},
	{"--main=exported"},
	{"--main=hidden"},
	{"--main=mistake"},
	{"--main=mistake", "--invariant=divides"},
	{"--main=mistaken_observation"},
	{"--main=mistaken_observation", "--no-invariant"},
	{"--main=mistaken_observation", "--no-invariant", "--search-observations"},
	{"--main=ring"},
	{"--main=lazy"},
	{"--main=large"},
	{"--main=unbounded"},
	{"--main=leak"},
	{"--main=exported_instance"},
	{"--main=no_initial_state"},
	{"--main=first_in_line"},
}
