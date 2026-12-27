package specgen

import (
	"io/fs"
	"path/filepath"

	"github.com/ymmt2005/goint/internal/resolve"
)

// Load reads the module main of main.qnt from the texts of files.
func Load(files map[string]string) (*resolve.Program, *resolve.Module, error) {
	p, err := resolve.LoadWith("main.qnt", func(path string) ([]byte, error) {
		if text, ok := files[filepath.Base(path)]; ok {
			return []byte(text), nil
		}
		return nil, fs.ErrNotExist
	})
	if err != nil {
		return nil, nil, err
	}
	m, err := p.Main("main")
	return p, m, err
}
