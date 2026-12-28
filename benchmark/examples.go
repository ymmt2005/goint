//go:build unix

package main

import (
	"bytes"
	"cmp"
	"context"
	"errors"
	"fmt"
	"io"
	"path/filepath"
	"regexp"
	"slices"
	"strings"
	"time"

	"github.com/ymmt2005/goint/internal/conformance"
)

// unfinished has the examples of which neither goint nor TLC visited all states within 20 seconds and 8 GB. In most of them, a number or a list grows without end.
// The others have far too many states. There is no point in waiting for them.
var unfinished = []string{
	"classic/distributed/Bakery/bakery.qnt",
	"classic/distributed/ConsensusAlgorithm/ConsensusAlg.qnt",
	"classic/distributed/ConsensusAlgorithm/KSetAgreementConsensus.qnt",
	"classic/distributed/LamportMutex/LamportMutex.qnt",
	"classic/distributed/ReadersWriters/ReadersWriters.qnt",
	"cosmos/bank/bankTest.qnt",
	"cosmos/ics20/ics20.qnt",
	"cosmos/tendermint/TendermintModels.qnt",
	"cosmwasm/zero-to-hero/vote.qnt",
	"cryptography/utxo/utxo.qnt",
	"language-features/counters.qnt",
	"language-features/instances.qnt",
	"language-features/lists.qnt",
	"language-features/maps.qnt",
	"language-features/nondetEx.qnt",
	"language-features/option.qnt",
	"language-features/sets.qnt",
	"solidity/ERC20/erc20.qnt",
	"solidity/GradualPonzi/gradualPonzi.qnt",
	"solidity/SimplePonzi/simplePonzi.qnt",
}

// limit is how long each program may take for an example.
const limit = 2 * time.Minute

// answer is what one of the programs says about an example. If it has visited all states, why is empty.
type answer struct {
	states int
	wall   time.Duration
	why    string
}

const (
	tooLong = "too long"
	failed  = "an error"
)

func (a answer) String() string {
	switch {
	case a.why != "":
		return a.why
	case a.wall < 100*time.Millisecond:
		return fmt.Sprintf("%d ms", max(1, a.wall.Milliseconds()))
	}
	return seconds(a.wall)
}

// compareExamples runs all other examples of Quint with the flags of Quint's own script. Both programs can use 8 GB, which Quint gives to TLC.
func compareExamples(ctx context.Context, w io.Writer, run runner, dir, goint, quint string) error {
	root, err := filepath.Abs(filepath.Join("internal/conformance", conformance.UpstreamDir))
	if err != nil {
		return err
	}
	names, err := conformance.ExampleNames(root)
	if err != nil {
		return err
	}
	fmt.Fprint(w, "| Example | States | goint | Quint with TLC |\n|---|--:|--:|--:|\n")
	var refused, others []string
	var sums [2]time.Duration
	both := 0
	for _, name := range names {
		if slices.Contains(unfinished, name) {
			continue
		}
		file, flags := filepath.Join(root, name), conformance.ExampleFlags[name]
		own := []string{goint, "verify", file, "--max-memory=8"}
		if !slices.ContainsFunc(flags, func(f string) bool { return strings.HasPrefix(f, "--invariant=") }) {
			// goint wants to know that this is on purpose. TLC then visits the states without a word.
			own = append(own, "--no-invariant")
		}
		a, err := ask(ctx, run, dir, gointStates, append(own, flags...))
		if err != nil {
			return err
		}
		b, err := ask(ctx, run, dir, tlcStates, append([]string{quint, "verify", file, "--backend=tlc", "--verbosity=3"}, flags...))
		if err != nil {
			return err
		}
		switch {
		case a.why == "" && b.why == "":
			if a.states != b.states {
				return fmt.Errorf("%s: goint finds %d states, and TLC %d", name, a.states, b.states)
			}
			both++
			sums[0], sums[1] = sums[0]+a.wall, sums[1]+b.wall
		case a.why == failed && b.why == failed:
			refused = append(refused, name)
			continue
		case a.why != "" && b.why != "":
			others = append(others, fmt.Sprintf("%s (goint: %s, TLC: %s)", name, a, b))
			continue
		}
		fmt.Fprintf(w, "| `%s` | %d | %s | %s |\n", name, cmp.Or(a.states, b.states), a, b)
	}
	fmt.Fprintf(w, "\nBoth visit all states of %d examples, and find the same number: goint in %s, Quint with TLC in %s.\n", both, seconds(sums[0]), seconds(sums[1]))
	fmt.Fprintf(w, "\nLeft out are %d without an end or with far too many states: %s\n", len(unfinished), strings.Join(unfinished, ", "))
	fmt.Fprintf(w, "\nBoth refuse %d, most of them libraries: %s\n", len(refused), strings.Join(refused, ", "))
	if len(others) > 0 {
		fmt.Fprintf(w, "\nNeither visits all states of these %d more: %s\n", len(others), strings.Join(others, ", "))
	}
	return nil
}

// runner is run, or what a test has in its place. The error has the method ExitCode if the program failed.
type runner func(ctx context.Context, dir string, quint bool, env, args []string) (usage, []byte, error)

// ask runs a program on an example, up to the limit. An error means that it did not run at all.
func ask(ctx context.Context, run runner, dir string, found *regexp.Regexp, args []string) (answer, error) {
	limited, cancel := context.WithTimeout(ctx, limit)
	defer cancel()
	u, text, err := run(limited, dir, found == tlcStates, nil, args)
	switch exit := (interface{ ExitCode() int })(nil); {
	case ctx.Err() != nil:
		return answer{}, ctx.Err()
	case errors.Is(err, errWatch):
		return answer{}, err
	case limited.Err() != nil:
		return answer{why: tooLong}, nil
	case bytes.Contains(text, []byte("No space left on device")):
		return answer{}, fmt.Errorf("%s: TLC has no space left for its states. Let TMPDIR name a directory on a larger disk", args[2])
	case errors.As(err, &exit) && exit.ExitCode() == 3:
		return answer{why: "too much memory"}, nil
	case errors.As(err, &exit):
		return answer{why: failed}, nil
	case err != nil:
		return answer{}, err
	}
	n, err := count(found, text)
	if err != nil {
		return answer{}, fmt.Errorf("%s: %w", args[2], err)
	}
	return answer{states: n, wall: u.wall}, nil
}
