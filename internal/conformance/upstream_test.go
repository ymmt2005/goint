package conformance

import (
	"io/fs"
	"path/filepath"
	"testing"

	"github.com/ymmt2005/goint/internal/resolve"
	"github.com/ymmt2005/goint/internal/types"
)

// TestExampleTypes checks that all examples of Quint have correct types, as Quint says. Many have no init, so nothing else looks at all of them.
func TestExampleTypes(t *testing.T) {
	files := 0
	err := filepath.WalkDir(UpstreamDir, func(path string, d fs.DirEntry, err error) error {
		if err != nil || filepath.Ext(path) != ".qnt" {
			return err
		}
		files++
		p, err := resolve.Load(path)
		if err == nil {
			_, err = types.Check(p)
		}
		if err != nil {
			t.Errorf("%s: %v", path, err)
		}
		return nil
	})
	if err != nil || files < 77 {
		t.Errorf("%d files, %v", files, err)
	}
}
