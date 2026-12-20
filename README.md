# Sum capacity at every power for symmetric Gaussian interference channels with sufficiently weak interference

Robin Wydaeghe | Department of Information Technology, Ghent University–imec, Belgium | 20 December 2026

[Paper (PDF)](paper.pdf) | [Zenodo](https://doi.org/10.5281/zenodo.25436839) | [Website](https://robinwydaeghe.com/sum-capacity/) | [Lean supplement (ZIP)](https://github.com/rwydaegh/sum-capacity/releases/download/v1.0/six-regimes-lean.zip) | [Proof guide](SCOPE.md) | [Kernel checks](formal/six/lean/REPLAY.txt)

When should two senders take turns? If they have equal power budgets and the interference is sufficiently weak, we give the highest combined rate at every power. The formula changes at five powers. At low powers, both senders transmit and each receiver treats interference as noise. At intermediate powers the senders take turns. At higher powers both receivers decode part of the interference.

At most three Gaussian phases suffice. The upper bound applies to arbitrary codes. One positive threshold on the cross power gain works for every power and for either sign of each cross coefficient. We do not know a numerical value for this threshold.

## What Lean checks

The Lean files prove Theorem 1. [Six.sum_capacity_at_every_power](formal/six/lean/Six/HighTheorem.lean) gives the six formulas and their transition powers. The shorter statement [Six.three_phases](formal/six/lean/Six/HighTheorem.lean) says that the maximum over three Gaussian phases equals the sum capacity.

[Check.lean](formal/six/lean/Check.lean) prints the channel model, the two statements and their axiom dependencies. The [proof guide](SCOPE.md) connects these definitions to the paper.

Install Git and [Elan](https://github.com/leanprover/elan). From the repository root, run

```sh
cd formal/six/lean
lake exe cache get
LEAN_NUM_THREADS=2 lake build +Six:olean
lake env lean Check.lean
```

The only expected axioms are `propext`, `Classical.choice` and `Quot.sound`. Lean4Lean checked 77,681 declarations, including dependencies. The reference kernel accepted the same export in paranoid mode. See [README.txt](README.txt) for the build requirements. To check the files in the repository, run `sha256sum -c SHA256SUMS` at the repository root.

## Citation

Robin Wydaeghe (2026). *Sum capacity at every power for symmetric Gaussian interference channels with sufficiently weak interference*. Version 1. Zenodo. [doi:10.5281/zenodo.25436840](https://doi.org/10.5281/zenodo.25436840).

The [Gaussian counterexample](https://github.com/rwydaegh/gaussian-hk) and the [fixed-length counterexamples](https://github.com/rwydaegh/hk-fixed-length) concern other channels. Here the two power budgets are equal and the common cross power gain is sufficiently small.

Robin Wydaeghe directed the research and helped develop the tools for coordinating OpenAI Codex agents. The agents developed the proofs, wrote the Lean code, drafted the manuscript and prepared the figure.
