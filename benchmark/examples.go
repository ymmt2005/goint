//go:build unix

package main

import (
	"bytes"
	"cmp"
	"context"
	"errors"
	"fmt"
	"io"
	"io/fs"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"slices"
	"strconv"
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
func compareExamples(ctx context.Context, w io.Writer, dir, goint, quint string) error {
	root, err := filepath.Abs(filepath.Join("internal/conformance", conformance.UpstreamDir))
	if err != nil {
		return err
	}
	var files []string
	if err := filepath.WalkDir(root, func(path string, _ fs.DirEntry, err error) error {
		if filepath.Ext(path) == ".qnt" {
			files = append(files, path)
		}
		return err
	}); err != nil {
		return err
	}
	fmt.Fprint(w, "| Example | States | goint | Quint with TLC |\n|---|--:|--:|--:|\n")
	var others []string
	var sums [2]time.Duration
	both := 0
	for _, file := range files {
		name, err := filepath.Rel(root, file)
		if err != nil {
			return err
		}
		name = filepath.ToSlash(name)
		if slices.Contains(unfinished, name) {
			continue
		}
		flags := conformance.ExampleFlags[name]
		own := []string{goint, "verify", file, "--max-memory=8"}
		if !slices.ContainsFunc(flags, func(f string) bool { return strings.HasPrefix(f, "--invariant=") }) {
			// goint wants to know that this is on purpose. TLC then visits the states without a word.
			own = append(own, "--no-invariant")
		}
		a, err := ask(ctx, dir, limit, gointStates, append(own, flags...))
		if err != nil {
			return err
		}
		b, err := ask(ctx, dir, limit, tlcStates, append([]string{quint, "verify", file, "--backend=tlc", "--verbosity=3"}, flags...))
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
		case a.why != "" && b.why != "":
			others = append(others, name)
			continue
		}
		fmt.Fprintf(w, "| `%s` | %d | %s | %s |\n", name, cmp.Or(a.states, b.states), a, b)
	}
	fmt.Fprintf(w, "\nBoth visit all states of %d examples, and find the same number: goint in %s, Quint with TLC in %s.\n", both, seconds(sums[0]), seconds(sums[1]))
	fmt.Fprintf(w, "\nLeft out are %d without an end or with far too many states: %s\n", len(unfinished), strings.Join(unfinished, ", "))
	fmt.Fprintf(w, "\nBoth refuse %d, most of them libraries: %s\n", len(others), strings.Join(others, ", "))
	return nil
}

// ask runs a program on an example. An error means that it did not run at all.
func ask(ctx context.Context, dir string, limit time.Duration, found *regexp.Regexp, args []string) (answer, error) {
	// A TLC that has to stop leaves its files behind.
	tmp := filepath.Join(dir, "tmp")
	if err := os.Mkdir(tmp, 0o755); err != nil {
		return answer{}, err
	}
	defer os.RemoveAll(tmp)
	limited, cancel := context.WithTimeout(ctx, limit)
	defer cancel()
	u, text, err := run(limited, dir, found == tlcStates, []string{"TMPDIR=" + tmp}, args)
	switch exit := (*exec.ExitError)(nil); {
	case ctx.Err() != nil:
		return answer{}, ctx.Err()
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
	match := found.FindSubmatch(text)
	if match == nil {
		return answer{}, fmt.Errorf("%s: no number of states in the output:\n%s", args[2], text)
	}
	n, err := strconv.Atoi(string(match[1]))
	return answer{states: n, wall: u.wall}, err
}
