"""List public proof roots in these sources and check their presence in a Lean export."""
import json
import re
import sys
from pathlib import Path

ALLOWED = {("propext",), ("Classical", "choice"), ("Quot", "sound")}


def roots():
    # These files use named sections and unannotated top-level theorem declarations.
    out = set()
    for path in sorted(Path("Six").glob("*.lean")):
        scope = []
        for line in re.sub(r"/-.*?-/", "", path.read_text(), flags=re.S).splitlines():
            if match := re.match(r"^(namespace|section) (\S+)", line):
                scope.append(match.groups())
            elif match := re.match(r"^end (\S+)", line):
                if not scope or scope.pop()[1] != match[1]:
                    raise SystemExit(f"Unmatched scope in {path}")
            elif match := re.match(r"^(?:theorem|lemma) ([^\s:(]+)", line):
                prefix = [name for kind, name in scope if kind == "namespace"]
                name = ".".join(prefix + [match[1]])
                if not name.startswith("Six.") or name in out:
                    raise SystemExit(f"Unexpected declaration {name}")
                out.add(name)
        if scope:
            raise SystemExit(f"Unclosed scope in {path}")
    if not out:
        raise SystemExit("Empty root list")
    return out


def audit(file, declarations):
    names = {0: ()}
    expected = {tuple(s.split(".")) for s in declarations}
    prefixes = {t[:i] for t in expected | ALLOWED for i in range(len(t) + 1)}
    seen = set()
    axioms = set()
    with open(file, encoding="utf-8") as f:
        meta = json.loads(next(f))["meta"]
        if meta["lean"]["version"] != "4.36.0" or meta["format"]["version"] != "3.1.0":
            raise SystemExit(f"Unexpected metadata {meta}")
        for i, line in enumerate(f, 2):
            r = json.loads(line)
            if "in" in r and "str" in r:
                piece = r["str"]
                if piece["pre"] in names:
                    t = names[piece["pre"]] + (piece["str"],)
                    if t in prefixes:
                        names[r["in"]] = t
            if "axiom" in r:
                ax = r["axiom"]
                t = names.get(ax["name"])
                if t not in ALLOWED or ax["isUnsafe"] is not False:
                    raise SystemExit(f"Unapproved axiom on line {i}: {ax}")
                axioms.add(t)
            if "thm" in r:
                t = names.get(r["thm"]["name"])
                if t in expected:
                    seen.add(t)
    if expected != seen:
        raise SystemExit(f"Missing roots: {sorted(expected - seen)}")
    print(f"{len(seen)} public theorem roots found")
    print("Axioms used:", ", ".join(sorted(".".join(n) for n in axioms)))


if __name__ == "__main__":
    if len(sys.argv) == 1:
        print(*sorted(roots()), sep="\n")
    else:
        audit(sys.argv[1], roots())
