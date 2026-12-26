package main

import (
	"encoding/json"
	"fmt"
	"os"
	"path/filepath"
	"regexp"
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
	want := conformance.Syntax{Quint: strings.TrimSpace(version), Trees: map[string]conformance.Tree{}, Refused: map[string]bool{}}
	texts, err := conformance.RefusedTexts(filepath.Join(dir, "refused.txt"))
	if err != nil {
		return err
	}
	var g group
	var mu sync.Mutex
	for _, name := range []string{"syntax.qnt", "operators.qnt", "models.qnt"} {
		g.start(func() error {
			b, refused, err := parsed(quint, filepath.Join(dir, name), name)
			if err != nil || refused {
				return fmt.Errorf("%s: refused: %v: %w", name, refused, err)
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
			_, refused, err := parsed(quint, path, name)
			mu.Lock()
			defer mu.Unlock()
			want.Refused[text] = refused
			return err
		})
	}
	if err := g.wait(); err != nil {
		return err
	}
	return write(filepath.Join(dir, "testdata", "syntax.want.json"), want)
}

var errorCode = regexp.MustCompile(`^\[QNT(\d+)\]`)

// parsed returns the output of quint parse for a file, and whether it is against the syntax.
// Quint may also find unknown names there, which does not matter.
func parsed(quint, path, name string) (out []byte, refused bool, err error) {
	to := filepath.Join(work, name+".parsed.json")
	_, runErr := output(quint, "", "parse", path, "--out", to)
	if out, err = os.ReadFile(to); err != nil {
		return nil, false, fmt.Errorf("%w: %w", err, runErr)
	}
	var file struct {
		Errors []struct{ Explanation string }
	}
	if err := json.Unmarshal(out, &file); err != nil {
		return nil, false, err
	}
	for _, e := range file.Errors {
		m := errorCode.FindStringSubmatch(e.Explanation)
		if m == nil {
			return nil, false, fmt.Errorf("an error without a code: %s", e.Explanation)
		}
		// The codes up to 17 are about syntax, but for 13, which is about a file.
		if n, _ := strconv.Atoi(m[1]); n <= 17 && n != 13 {
			refused = true
		}
	}
	return out, refused, nil
}
