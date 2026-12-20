#!/usr/bin/env bash
# From the pinned Lean environment, after building the modules.
set -euo pipefail
cd "$(dirname "$0")"
umask 077
export LEAN_NUM_THREADS=2
export LEAN_PATH="$PWD/.lake/build/lib/lean:${LETTERS_LIB:-$PWD/../../lean/.lake/build/lib/lean}"
for dir in "$PWD"/.lake/packages/*; do LEAN_PATH="$LEAN_PATH:$dir/.lake/build/lib/lean"; done
out=$(mktemp -d .lake/replay.XXXXXXXX)
echo "Replay directory $out"
for tool in lean leanexport lean4lean leanchecker-paranoid; do
    command -v "$tool" || exit 1
done
sha256sum Six.lean Six/*.lean lean-toolchain lake-manifest.json lakefile.toml > "$out/inputs.sha256"
sha256sum "$(command -v lean)" "$(command -v leanexport)" "$(command -v lean4lean)" "$(command -v leanchecker-paranoid)" > "$out/tools.sha256"
for src in Six.lean Six/*.lean; do
    obj=".lake/build/lib/lean/${src%.lean}.olean"
    if [[ ! -s "$obj" || "$src" -nt "$obj" || "$obj" -nt .lake/build/lib/lean/Six.olean ]]; then
        echo "Rebuild first with lake build Six ($src)" >&2
        exit 1
    fi
done
sha256sum .lake/build/lib/lean/Six.olean .lake/build/lib/lean/Six/*.olean > "$out/objects.sha256"
python3 audit.py > "$out/roots.txt"
mapfile -t roots < "$out/roots.txt"
echo "Exporting ${#roots[@]} roots"
proof="$out/proof.ndjson"
leanexport Six -- "${roots[@]}" > "$proof" 2>"$out/export.err" || { cat "$out/export.err"; exit 1; }
if test -s "$out/export.err"; then cat "$out/export.err"; exit 1; fi
sha256sum "$proof" | tee "$out/export.sha256"
python3 audit.py "$proof" | tee "$out/audit.txt"
echo "Checking the same export with Lean4Lean and the paranoid reference kernel"
lean4lean --import "$proof" > "$out/lean4lean.txt" 2>&1 &
independent=$!
leanchecker-paranoid --from-export "$proof" > "$out/paranoid.txt" 2>&1 &
reference=$!
status=0
wait "$independent" || status=1
wait "$reference" || status=1
cat "$out/lean4lean.txt" "$out/paranoid.txt"
test "$status" = 0
grep -Eq '^checked [1-9][0-9]* declarations$' "$out/lean4lean.txt"
grep -Fxq 'Lean default kernel accepts the solution' "$out/paranoid.txt"
sha256sum -c --quiet "$out"/{export,inputs,tools,objects}.sha256
echo "Replay passed" | tee "$out/PASS"
