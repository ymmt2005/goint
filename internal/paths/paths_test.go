package paths

import (
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"testing"
)

// tree makes this in a new directory:
//
//	a/b/file
//	other/b/file
//	link -> a/b
//	other/in -> ../a/b
//	nowhere -> none
//
// links is false on a system that does not let everybody make a link, such as Windows.
func tree(t *testing.T) (dir string, links bool) {
	t.Helper()
	dir, err := filepath.EvalSymlinks(t.TempDir())
	if err != nil {
		t.Fatal(err)
	}
	for _, d := range []string{"a", "other"} {
		if err := os.MkdirAll(filepath.Join(dir, d, "b"), 0o700); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(filepath.Join(dir, d, "b", "file"), nil, 0o600); err != nil {
			t.Fatal(err)
		}
	}
	for name, to := range map[string]string{"link": "a/b", "other/in": "../a/b", "nowhere": "none"} {
		if err := os.Symlink(filepath.FromSlash(to), filepath.Join(dir, filepath.FromSlash(name))); err != nil {
			t.Logf("without links: %v", err)
			return dir, false
		}
	}
	return dir, true
}

// TestReal compares Real with what the system does with a path: it must have the same directory, and no link in its text. The shell can have entered the directory through a link.
func TestReal(t *testing.T) {
	dir, links := tree(t)
	from := []string{".", "a", "a/b", "other"}
	names := []string{".", "..", "b", "a", "a/b", "../a", "../b", "../../a/b", "./b/../b", "other/b"}
	if links {
		from = append(from, "link", "other/in")
		names = append(names, "link", "link/..", "../link", "in", "in/..", "in/../b", "../other/in/..", "link/../../link")
	}
	real := map[string]bool{}
	for _, d := range []string{".", "a", "a/b", "other", "other/b"} {
		real[filepath.Join(dir, filepath.FromSlash(d))] = true
	}
	tried := 0
	for _, f := range from {
		at := filepath.Join(dir, filepath.FromSlash(f))
		t.Chdir(at)
		for _, n := range names {
			for _, path := range []string{filepath.FromSlash(n), at + string(filepath.Separator) + filepath.FromSlash(n)} {
				want, err := os.Stat(path)
				if err != nil {
					continue
				}
				tried++
				got, err := Real(path)
				if err != nil {
					t.Fatalf("in %s, %s: %v", f, path, err)
				}
				if info, err := os.Stat(got); err != nil || !os.SameFile(info, want) || !real[got] && got != filepath.Dir(dir) {
					t.Errorf("in %s, %s: got %s, %v", f, path, got, err)
				}
			}
		}
	}
	if tried < 30 {
		t.Errorf("only %d paths are there", tried)
	}
}

func TestNumbers(t *testing.T) {
	dir, links := tree(t)
	at := func(p string) string { return filepath.Join(dir, filepath.FromSlash(p)) }
	same := [][2]string{{"a/b/file", "a/b/file"}, {"a", "a/b/.."}}
	different := [][2]string{{"a/b/file", "other/b/file"}, {"a/b", "other/b"}, {"a", "a/b"}, {"a/b", "a/b/file"}}
	if links {
		same = append(same, [2]string{"link/file", "a/b/file"}, [2]string{"link/file", "other/in/file"}, [2]string{"link", "a/b"})
	}
	var numbers Numbers
	for want, pairs := range map[bool][][2]string{true: same, false: different} {
		for _, p := range pairs {
			x, err1 := numbers.Of(at(p[0]))
			y, err2 := numbers.Of(at(p[1]))
			if err1 != nil || err2 != nil || (x == y) != want {
				t.Errorf("%v: got %d and %d, %v, %v, want the same: %v", p, x, y, err1, err2, want)
			}
		}
	}
	for _, p := range []string{"none", "nowhere", "a/b/none"} {
		if n, err := numbers.Of(at(p)); err == nil {
			t.Errorf("%s is not there, and has the number %d", p, n)
		}
	}
}

// TestJunction checks that the links that everybody can make on Windows, and that are no symbolic links, are no problem above or below a directory.
func TestJunction(t *testing.T) {
	if runtime.GOOS != "windows" {
		t.Skip("only Windows has junctions")
	}
	dir, _ := tree(t)
	junction := filepath.Join(dir, "junction")
	if out, err := exec.Command("cmd", "/c", "mklink", "/J", junction, filepath.Join(dir, "a")).CombinedOutput(); err != nil {
		t.Fatalf("%v: %s", err, out)
	}
	for _, d := range []string{junction, filepath.Join(junction, "b")} {
		real, err := Real(d)
		if err != nil {
			t.Fatal(err)
		}
		if got, err := Above(real, "other"); err != nil || got == "" {
			t.Errorf("above %s: got %q, %v", real, got, err)
		}
	}
}

func TestAbove(t *testing.T) {
	dir, _ := tree(t)
	for from, want := range map[string]string{"a/b": "a/b", "a/b/c": "a/b", "a": ""} {
		got, err := Above(filepath.Join(dir, from), "file")
		if want != "" {
			want = filepath.Join(dir, filepath.FromSlash(want))
		}
		if err != nil || got != want {
			t.Errorf("from %s: got %s, %v, want %s", from, got, err, want)
		}
	}
}
