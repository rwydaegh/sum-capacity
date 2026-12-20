Sum capacity at every power for symmetric Gaussian interference channels with sufficiently weak interference
Robin Wydaeghe
20 December 2026

The paper is in paper.pdf. SCOPE.md explains Theorem 1 and gives the
corresponding Lean definitions and statements.

To check the files, run the following command at the repository root.

    sha256sum -c SHA256SUMS

On macOS, use shasum -a 256 -c SHA256SUMS instead.

Install Git and Elan (https://github.com/leanprover/elan). The proof uses
Lean 4.36.0. The first build needs an internet connection and several GB
of disk space. Keep the two directories under formal/ together. The Six
project uses the Letters library from the fixed-length paper. Both have
pinned dependencies. Run these commands on Linux, macOS or Windows with WSL.

    cd formal/six/lean
    lake exe cache get
    LEAN_NUM_THREADS=2 lake build +Six:olean
    lake env lean Check.lean

The last command checks the two statements of the main result and prints
the axioms of the selected theorems. The only expected axioms are propext,
Classical.choice and Quot.sound. SCOPE.md also describes the two kernel
checks. The Lean sources and pins are identical to those in the release ZIP.
When using the ZIP, start in six-regimes/ and use six/lean/ as the project
directory.

OpenAI Codex agents wrote the Lean code as part of the research directed
by Robin Wydaeghe.
