// Package paths says which file or directory a path stands for. One can have many names: through a symbolic link, with ../ after one, or with other letters on a system that ignores their case.
// So whether two paths stand for the same is a question to the system, and not to their texts.
package paths

import (
	"errors"
	"io/fs"
	"os"
	"path/filepath"
	"runtime"
)

// Numbers gives each file and each directory a number, from 1 on. The zero value is ready to use.
type Numbers struct {
	all []os.FileInfo
	// known has the numbers by the paths that somebody has asked for.
	known map[string]int
}

// Of returns the number of what a path leads to. It must be there.
func (n *Numbers) Of(path string) (int, error) {
	if i, ok := n.known[path]; ok {
		return i, nil
	}
	info, err := os.Stat(path)
	if err != nil {
		return 0, err
	}
	i := 0
	for i < len(n.all) && !os.SameFile(info, n.all[i]) {
		i++
	}
	if i == len(n.all) {
		n.all = append(n.all, info)
	}
	if n.known == nil {
		n.known = map[string]int{}
	}
	n.known[path] = i + 1
	return i + 1, nil
}

// Real returns the absolute path of a directory without symbolic links.
func Real(dir string) (string, error) {
	switch {
	case runtime.GOOS == "windows":
		// There, ../ goes back in the text, also after a link. EvalSymlinks does not know that, so the text must be clean before. A path can also start with a drive or a root only.
		abs, err := filepath.Abs(dir)
		if err != nil {
			return "", err
		}
		dir = abs
	case !filepath.IsAbs(dir):
		// The working directory can have the name of a link, from the shell. ../ leads out of where that link leads to, so nothing may clean the text before EvalSymlinks.
		wd, err := os.Getwd()
		if err != nil {
			return "", err
		}
		dir = wd + string(filepath.Separator) + dir
	}
	real, err := filepath.EvalSymlinks(dir)
	if err != nil && runtime.GOOS == "windows" {
		// It cannot go through a junction or a volume in a directory, https://go.dev/issue/82447. The name without links is only nicer there, since ../ goes back in the text.
		if _, err := os.Stat(dir); err == nil {
			return dir, nil
		}
	}
	return real, err
}

// Above returns the nearest directory that has an entry with a name, from a directory upwards. It is empty if there is none. It goes up the text of the path.
func Above(dir, name string) (string, error) {
	abs, err := filepath.Abs(dir)
	if err != nil {
		return "", err
	}
	for dir := abs; ; dir = filepath.Dir(dir) {
		if _, err := os.Lstat(filepath.Join(dir, name)); err == nil {
			return dir, nil
		} else if !errors.Is(err, fs.ErrNotExist) {
			return "", err
		}
		if dir == filepath.Dir(dir) {
			return "", nil
		}
	}
}
