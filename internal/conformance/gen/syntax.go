package main

import (
	"encoding/json"
	"fmt"
	"os"
	"path/filepath"
	"regexp"
	"slices"
	"strconv"
	"strings"
	"sync"

	"github.com/ymmt2005/goint/internal/conformance"
)

// syntaxTrees records the trees of quint parse for the specs in the directory, and which of
// the texts in refused.txt Quint refuses.
func syntaxTrees(quint, dir string) error {
	version, err := output(quint, "", "--version")
	if err != nil {
		return err
	}
	want := conformance.Syntax{Quint: strings.TrimSpace(version), Trees: map[string]conformance.Tree{}, Refused: map[string][]string{}}
	texts, err := conformance.RefusedTexts(filepath.Join(dir, "refused.txt"))
	if err != nil {
		return err
	}
	var g group
	var mu sync.Mutex
	for _, name := range []string{"syntax.qnt", "operators.qnt", "models.qnt"} {
		g.start(func() error {
			b, codes, err := parsed(quint, filepath.Join(dir, name), name)
			if err != nil || len(codes) > 0 {
				return fmt.Errorf("%s: refused: %v: %w", name, codes, err)
			}
			tree, err := conformance.TreeOfQuint(b)
			mu.Lock()
			defer mu.Unlock()
			want.Trees[name] = tree
			return err
		})
	}
	for i, text := range texts {
		g.start(func() error {
			name := fmt.Sprintf("refused%d", i)
			path := filepath.Join(work, name+".qnt")
			if err := os.WriteFile(path, []byte(text+"\n"), 0o644); err != nil {
				return err
			}
			_, codes, err := parsed(quint, path, name)
			mu.Lock()
			defer mu.Unlock()
			want.Refused[text] = codes
			return err
		})
	}
	if err := g.wait(); err != nil {
		return err
	}
	return write(filepath.Join(dir, "testdata", "syntax.want.json"), want)
}

var errorCode = regexp.MustCompile(`^\[(QNT(\d+))\]`)

// parsed returns the output of quint parse for a file, and the codes of what is against the syntax.
// Quint may also find unknown names there, which does not matter.
func parsed(quint, path, name string) (out []byte, codes []string, err error) {
	to := filepath.Join(work, name+".parsed.json")
	_, runErr := output(quint, "", "parse", path, "--out", to)
	if out, err = os.ReadFile(to); err != nil {
		return nil, nil, fmt.Errorf("%w: %w", err, runErr)
	}
	var file struct {
		Errors []struct{ Explanation string }
	}
	if err := json.Unmarshal(out, &file); err != nil {
		return nil, nil, err
	}
	for _, e := range file.Errors {
		m := errorCode.FindStringSubmatch(e.Explanation)
		if m == nil {
			return nil, nil, fmt.Errorf("an error without a code: %s", e.Explanation)
		}
		// The codes up to 17 are about syntax, but for 13, which is about a file.
		if n, _ := strconv.Atoi(m[2]); n <= 17 && n != 13 && !slices.Contains(codes, m[1]) {
			codes = append(codes, m[1])
		}
	}
	slices.Sort(codes)
	return out, codes, nil
}
