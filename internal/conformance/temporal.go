package conformance

import (
	"cmp"
	"os"
	"path/filepath"
	"regexp"
	"strings"
)

// Temporal is what TLC says about the calls of TemporalCalls.
type Temporal struct {
	// Quint is the version of Quint.
	Quint string `json:"quint"`
	// Answers has Holds, Violated, Fails, or Refused with the reason, by the name of the call.
	Answers map[string]string `json:"answers"`
}

// TemporalCall is a call of quint verify with a temporal property.
type TemporalCall struct {
	// File is a path in the directory of the suite.
	File, Main, Property string
	// Step is another step than step, if it is there.
	Step string
	// Alone says that the file must have no other question for this call.
	Alone bool
}

// IsMistake reports whether TLC should stop, since a condition has a mistake. TLC does not always say so, so the name of the property does.
func (c TemporalCall) IsMistake() bool { return strings.HasPrefix(c.Property, "p_mistake_") }

func (c TemporalCall) String() string {
	return strings.TrimSpace(strings.Join([]string{filepath.Base(c.File), c.Main, c.Property, c.Step}, " "))
}

// StepName returns the step of the call.
func (c TemporalCall) StepName() string { return cmp.Or(c.Step, "step") }

// ModuleHead matches the first line of a module, with its name.
var ModuleHead = regexp.MustCompile(`(?m)^module (\w+) \{`)

var question = regexp.MustCompile(`(?m)^  temporal (p_\w+) = .*\n`)

// Text returns the text of the file for the call.
func (c TemporalCall) Text(file string) string {
	if !c.Alone {
		return file
	}
	return question.ReplaceAllStringFunc(file, func(line string) string {
		if question.FindStringSubmatch(line)[1] == c.Property {
			return line
		}
		return ""
	})
}

// TemporalCalls returns the questions of temporal.qnt, and the temporal properties of Quint's own tests and examples. dir is the directory of the suite.
//
// Some examples have more temporal properties, but TLC is too slow for them or finds too many states: ewd426_4, prisoners3, ReadersWriters_5 and two_layered_cache.
func TemporalCalls(dir string) ([]TemporalCall, error) {
	b, err := os.ReadFile(filepath.Join(dir, "temporal.qnt"))
	if err != nil {
		return nil, err
	}
	var calls []TemporalCall
	add := func(file, main string, properties ...string) {
		for _, p := range properties {
			p, step, _ := strings.Cut(p, " ")
			calls = append(calls, TemporalCall{File: file, Main: main, Property: p, Step: step})
		}
	}
	text := string(b)
	for _, h := range ModuleHead.FindAllStringSubmatchIndex(text, -1) {
		module, _, _ := strings.Cut(text[h[1]:], "\n}\n")
		for _, q := range question.FindAllStringSubmatch(module+"\n", -1) {
			calls = append(calls, TemporalCall{File: "temporal.qnt", Main: text[h[2]:h[3]], Property: q[1], Alone: true})
		}
	}
	const fixtures, examples = "testdata/quint-fixtures/", UpstreamDir + "/"
	actions := fixtures + "actionProperties.qnt"
	add(actions, "intro", "increasing", "jumpsViolated", "nextHolds")
	add(actions, "conditional", "killSwitchViolated", "lockstep", "machineKeepsInv", "worldKeepsInvViolated")
	add(actions, "credits", "changeProp")
	add(actions, "creditsUnguarded", "changePropViolated")
	add(actions, "serverStatus", "noSkipBoot", "neverOnlineViolated")
	add(actions, "transitions", "validTransitions", "neverBackToAViolated")
	add(actions, "conditionalTransitions", "abIncrements", "onlyAcDecrements", "cbIncrementsViolated")
	add(actions, "concurrentTransitions", "machinesTransitions", "machinesTransitions adversarialStep")
	add(actions, "lock", "lockRelease", "lockRelease stealingStep")
	add(actions, "appendOnlyLog", "appendOnly", "logFrozenViolated")
	add(actions, "stickyFlag", "flagSticks", "neverSetViolated")
	add(actions, "nonNull", "staysNonNull", "frozenOnceSetViolated")
	add(actions, "clientQueue", "stickyClient", "stickyClient impatientStep")
	add(actions, "notes", "machineInfinitelyOften", "machineInfinitelyOftenViolated", "rareWorldResilient", "rareWorldResilientViolated")
	add(fixtures+"tlcLeadsTo.qnt", "tlcLeadsTo", "zeroLeadsToTwo", "alwaysEventuallyZero", "zeroLeadsToFive", "zeroLeadsToTwoNoFairness")
	add(fixtures+"temporalTest.qnt", "temporalTest", "eventuallyZero", "eventuallyOne", "eventuallyFive")
	add(examples+"language-features/weakFairness.qnt", "weakFairness", "eventuallyDone", "notDoneLeadsToDone", "notDoneLeadsToDoneNoFairness")
	add(examples+"language-features/strongFairness.qnt", "strongFairness", "eventuallyHundredDegrees", "eventuallyHundredDegreesWeakOnly")
	distributed := examples + "classic/distributed/"
	add(distributed+"ewd840/ewd840.qnt", "ewd840_3", "NeverChangeColor", "liveness", "falseLiveness",
		"AllNodesTerminateIfNoMessages", "AllNodesTerminateIfNoMessagesFairSystem", "AllNodesTerminateIfNoMessagesFairStep")
	add(distributed+"TwoPhaseCommit/two_phase_commit.qnt", "two_phase_commit_3", "commitStays")
	add(distributed+"ewd426/ewd426.qnt", "broken_ewd426", "convergence", "closure", "persistence")
	add(distributed+"ewd426/ewd426_3.qnt", "ewd426_3", "convergence", "closure", "persistence")
	add(distributed+"DiningPhilosophers/DiningPhilosophers5.qnt", "DiningPhilosophers5", "DeadlockProperty", "DeadlockFreedom", "LivelockFreedom")
	add(examples+"classic/sequential/BinSearch/BinSearch.qnt", "BinSearch10", "Progress")
	add(examples+"games/tictactoe/tictactoe.qnt", "tictactoe", "XMustEventuallyWin")
	return calls, nil
}
