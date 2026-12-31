#!/usr/bin/env python3
"""How many mistakes do histories find?

    python3 oss/measure.py DIRECTORY HISTORIES.json ...

DIRECTORY is one of the examples here, such as oss/etcd, and the files with histories are in it.
Each entry of mistakes/*.json changes one file of the library that the example tests. This script builds the test with each of these mistakes, one at a time, in a copy of the library, and
runs it with each file of histories. The unchanged library must pass. Four tests run at the same time, and with the histories of oss/tidb/goint.yaml, each of them needs up to 3 GB of memory.
"""
import concurrent.futures as cf
import glob
import json
import os
import shutil
import subprocess
import sys
import tempfile

LIBRARY = {"etcd": "go.etcd.io/raft/v3", "tidb": "github.com/tikv/client-go/v2", "kafka": "github.com/twmb/franz-go/pkg/kfake"}


def main():
    if len(sys.argv) < 3:
        sys.exit(__doc__)
    directory, files = os.path.abspath(sys.argv[1]), [os.path.abspath(f) for f in sys.argv[2:]]

    def go(*args):
        p = subprocess.run(["go", *args], cwd=directory, capture_output=True, text=True)
        if p.returncode != 0:
            sys.exit(p.stdout + p.stderr)
        return p.stdout.strip()

    module = LIBRARY[os.path.basename(directory)]
    lists = {os.path.basename(f)[:-5]: json.load(open(f, encoding="utf-8")) for f in sorted(glob.glob(directory + "/mistakes/*.json"))}
    mistakes = [(name, m) for name, ms in lists.items() for m in ms if m.get("visible", True)]
    with tempfile.TemporaryDirectory() as tmp, cf.ThreadPoolExecutor(4) as pool:
        # Go does not replace files in the module cache, and these are read-only.
        library, modfile = tmp + "/library", tmp + "/go.mod"
        shutil.copytree(json.loads(go("mod", "download", "-json", module))["Dir"], library, copy_function=shutil.copyfile)
        for path, _, _ in os.walk(library):
            os.chmod(path, 0o755)
        for f in ("go.mod", "go.sum"):
            shutil.copyfile(f"{directory}/{f}", f"{tmp}/{f}")
        go("mod", "edit", f"-replace={module}={library}", f"-replace=github.com/ymmt2005/goint={os.path.dirname(os.path.dirname(directory))}", modfile)

        def failures(mistake):
            """What the test says for each of the files that make it fail with this mistake, or with the unchanged library if it is None, and otherwise nothing."""
            with tempfile.TemporaryDirectory(dir=tmp) as work:
                overlay = {}
                if mistake:
                    source = os.path.join(library, mistake["file"])
                    text = open(source, encoding="utf-8").read()
                    for old, new in mistake["edits"]:
                        if text.count(old) != 1:
                            sys.exit(f"{mistake['name']} does not fit to this version of the library")
                        text = text.replace(old, new)
                    overlay[source] = work + "/changed.go.txt"
                    with open(overlay[source], "w", encoding="utf-8") as f:
                        f.write(text)
                with open(work + "/overlay.json", "w") as f:
                    json.dump({"Replace": overlay}, f)
                go("test", "-c", "-vet=off", "-ldflags=-s -w", f"-modfile={modfile}", f"-overlay={work}/overlay.json", "-o", work + "/test.exe", ".")
                # A test that hangs has noticed the mistake, too.
                def run(f):
                    p = subprocess.run([work + "/test.exe", "-test.failfast", "-test.timeout=10m"], cwd=directory, env={**os.environ, "HISTORIES": f, "GOMAXPROCS": "2"}, capture_output=True, text=True)
                    out = p.stdout + p.stderr
                    if p.returncode < 0 or "out of memory" in out:
                        sys.exit(f"the test needs more memory with {f}:\n{out[-2000:]}")
                    return p.returncode != 0 and (out or "failed")
                return [run(f) for f in files]

        for f, failed in zip(files, failures(None)):
            if failed:
                sys.exit(f"the unchanged library fails with {f}:\n{failed}")
        found = list(pool.map(failures, [m for _, m in mistakes]))
        for i, f in enumerate(files):
            for name in lists:
                here = [ok[i] for ok, (n, _) in zip(found, mistakes) if n == name]
                print(f"{f}: {name}: found {sum(map(bool, here))} of {len(here)}")
            for ok, (name, m) in zip(found, mistakes):
                if not ok[i]:
                    print(f"  not found: {name}: {m['name']}")


main()
