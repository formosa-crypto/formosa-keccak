#!/usr/bin/env python3
"""Copy the FIPS 202 code and proofs of formosa-libjade into this repository.

  scripts/sync-libjade.py LIBJADE           copy from the HEAD of the clone LIBJADE
  scripts/sync-libjade.py --check LIBJADE   compare with the commit in flake.nix

Verbatim, but for the lines in CHANGED: the directories DIRS.  From
proofs/core and proofs/arrays, which libjade shares with ML-KEM and ML-DSA:
only the theories that the proofs of this repository require, directly or not.
Everything else (proofs/fips202-barray, tests, benchmarks) is this
repository's own.

The commit is the one of the flake input `libjade`, which also gives the
toolchain.  Copying updates it in flake.nix; run `nix flake lock` afterwards.
"""
import os
import re
import subprocess
import sys

DIRS = ["src/fips202", "proofs/fips202", "proofs/safety"]
SHARED = ["proofs/core", "proofs/arrays"]
OWN = ["proofs/fips202-barray"]
# path -> (libjade's line, ours)
CHANGED = {
    # in EasyCrypt before 33baa91, the axiom bvudivP assumes a nonzero divisor
    "proofs/core/eclib/CircuitBindings.ec":
        (b"realize bvudivP by exact WE.to_uintUD.",
         b"realize bvudivP by move=> *; exact WE.to_uintUD."),
}
FLAKE = "flake.nix"
PIN = re.compile(r"(formosa-crypto/formosa-libjade/)([0-9a-f]{40})")

REQUIRE = re.compile(
    r"\brequire\s*(?:import\b|export\b)?\s*((?:[\w()*-]+\s*)+)\.(?=\s|$)")


def git(repo, *args):
    return subprocess.run(["git", "-C", repo, *args], check=True,
                          stdout=subprocess.PIPE).stdout


def strip_comments(s):
    out, depth = [], 0
    for tok in re.split(r"(\(\*|\*\))", s):
        if tok == "(*":
            depth += 1
        elif tok == "*)" and depth:
            depth -= 1
        elif not depth:
            out.append(tok)
    return " ".join(out)


def requires(text):
    return {n.strip("()*-").lower()
            for m in REQUIRE.findall(strip_comments(text)) for n in m.split()}


def theory(path):
    base, ext = os.path.splitext(os.path.basename(path))
    return base.lower() if ext in (".ec", ".eca") else None


def expected(libjade, rev, top):
    """path -> content of every file that comes from libjade"""
    tree = git(libjade, "ls-tree", "-r", "--name-only", rev, *DIRS, *SHARED)
    paths = tree.decode().splitlines()
    read = lambda p: git(libjade, "show", f"{rev}:{p}")
    files = {p: read(p) for p in paths if p.startswith(tuple(d + "/" for d in DIRS))}
    shared = {theory(p): p for p in paths if p not in files and theory(p)}
    todo = [c.decode() for p, c in files.items() if theory(p)]
    for d in OWN:
        for r, _, fs in os.walk(os.path.join(top, d)):
            todo += [open(os.path.join(r, f)).read() for f in fs if theory(f)]
    while todo:
        for name in requires(todo.pop()):
            p = shared.get(name)
            if p and p not in files:
                files[p] = read(p)
                todo.append(files[p].decode())
    core = "proofs/core/easycrypt.project"
    files[core] = read(core)
    for p, (theirs, ours) in CHANGED.items():
        if files.get(p, b"").count(theirs) != 1:
            sys.exit(f"{p}: libjade's line has changed, update CHANGED")
        files[p] = files[p].replace(theirs, ours)
    return files


def main():
    args = sys.argv[1:]
    check = "--check" in args
    args = [a for a in args if a != "--check"]
    if len(args) != 1:
        sys.exit(__doc__)
    top = git(".", "rev-parse", "--show-toplevel").decode().strip()
    flake = os.path.join(top, FLAKE)
    pinned = PIN.search(open(flake).read()).group(2)
    rev = pinned if check else git(args[0], "rev-parse", "HEAD").decode().strip()
    files = expected(args[0], rev, top)
    ours = set(git(top, "ls-files", "-co", "--exclude-standard",
                   *DIRS, *SHARED).decode().splitlines())
    ours = {p for p in ours if os.path.exists(os.path.join(top, p))}
    extra = sorted(ours - set(files))
    differ = []
    for p, c in files.items():
        q = os.path.join(top, p)
        if not os.path.exists(q) or open(q, "rb").read() != c:
            differ.append(p)
    if check:
        for p in sorted(differ):
            print("differs from libjade:", p)
        for p in extra:
            print("not in libjade, or not required:", p)
        print(f"{len(files)} files of formosa-libjade {rev[:12]}:",
              "in sync" if not differ and not extra else "NOT in sync")
        sys.exit(1 if differ or extra else 0)
    for p in differ:
        q = os.path.join(top, p)
        os.makedirs(os.path.dirname(q), exist_ok=True)
        open(q, "wb").write(files[p])
    for p in extra:
        os.remove(os.path.join(top, p))
    print(f"{len(files)} files from {rev[:12]}: {len(differ)} written, {len(extra)} removed")
    if rev != pinned:
        text = PIN.sub(r"\g<1>" + rev, open(flake).read())
        open(flake, "w").write(text)
        print("flake.nix updated: run `nix flake lock`")


if __name__ == "__main__":
    main()
