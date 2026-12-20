# Sum capacity at every power for symmetric Gaussian interference channels with sufficiently weak interference

## Which maximum does the paper compute?

Each sender has power at most $P$. The number $g$ is the squared cross coefficient. Lean uses two real coefficients $a$ and $b$ with $a^2=b^2=g$, so each sign can be chosen independently.

Start with these two definitions.

* [`Letters.Operational.sumCapacity`](formal/lean/Letters/Operational.lean) takes the supremum of the sums of achievable rates. The messages are independent and uniform. Each codeword has energy at most $nP$. A decoder is a measurable function of its own observation. For every error tolerance and every minimum block length there must be a code that meets both rate targets to within that tolerance. The probability that either decoder fails must be at most the same tolerance.
* [`Six.PaperFourth.sums`](formal/six/lean/Six/PaperFourth.lean) uses three Gaussian phases. The senders use equal total and private powers in the first phase. In the other two phases they exchange roles. One sends only a private message and the other sends only a common message. The two phases have equal duration. The same messages span all three phases. The rate constraints apply after averaging.

`Six.three_phases` says that the first quantity is the **greatest element** of the second set. In particular the Gaussian maximum is attained. The restriction to three phases applies only to the construction. The upper bound allows arbitrary codes.

## The six formulas

[`Six.sum_capacity_at_every_power`](formal/six/lean/Six/HighTheorem.lean) gives one positive threshold $g_0$. For every $0<g<g_0$ it gives a plan that works for both signs on each link and for all $P\ge 0$. The proof gives no numerical value of $g_0$.

| Question | Lean source |
|---|---|
| What does the theorem assert at a fixed gain? | [`AllPowers`](formal/six/lean/Six/HighPaper.lean) |
| What are the six rates in nats per channel use? | [`PaperFormulas`](formal/six/lean/Six/PaperFormulas.lean) uses closed intervals. Two formulas apply at each common endpoint. |
| Where do the formulas change? | [`Plan`](formal/six/lean/Six/Schedule.lean) uses $m=g^2P$. [`Transitions`](formal/six/lean/Six/HighTransitions.lean) gives the small-gain expansions for these same points. The fifth point is $g^2P_*$ with [`star g`](formal/six/lean/Six/Basic.lean) equal to $P_*$. |
| Can both senders get half the sum? | [`Plan.achieves`](formal/six/lean/Six/Schedule.lean) proves membership of this pair in the operational region. [`PaperAttainment.mem`](formal/six/lean/Six/PaperAttainment.lean) covers the three-phase family, including zero power. |
| When is taking turns optimal? | [`Budgets.Optimal`](formal/six/lean/Six/Budgets.lean) allows unequal positive budgets. The criterion in `AllPowers` uses their average. The six capacity formulas themselves require equal budgets. |
| Can we decode each phase separately? | [`Separate.strict_loss`](formal/six/lean/Six/Separate.lean) proves a strict loss in the interior of the fourth range. The competing set takes the closure over arbitrary finite numbers of scalar Gaussian phases. |

## Following the upper bound

Start at [`Joins.Master.uniform`](formal/six/lean/Six/HighTransitions.lean). It combines the comparison at lower powers with the high-power bound. The split between these proofs is independent of the block length. [`Joins.Master`](formal/six/lean/Six/Joins.lean) is the comparison needed at lower powers.

[`master_of_measurements`](formal/six/lean/Six/HighMaster.lean) fixes the constants before choosing the gain. [`master_of_test`](formal/six/lean/Six/HighOutputPair.lean) reduces the comparison for two receivers to a test for one receiver. The two applications use the same pair of codewords and the same pilot tables. [`measurements_of_outputs`](formal/six/lean/Six/HighOutputs.lean) combines the output estimate with the entropy estimates on the actual observations.

The paper and Lean sometimes use different intermediate bounds. For example, the noisy probe estimate follows from a Gaussian density ratio in the paper. [`SyncProbeTilt`](formal/six/lean/Six/SyncProbeTilt.lean) proves the corresponding bound by changing the weights of a finite Gaussian mixture.

## Building the proof

Keep `formal/lean/` and `formal/six/` together. The former contains the fixed-length paper's library. The project in `formal/six/lean/` imports that library by a relative path. With Git and elan installed, run

```sh
cd formal/six/lean
lake exe cache get
LEAN_NUM_THREADS=2 lake build +Six:olean
lake env lean Check.lean
```

[Check.lean](formal/six/lean/Check.lean) prints the main statements, definitions and axiom dependencies. [REPLAY.txt](formal/six/lean/REPLAY.txt) records the source and tool hashes for the supplied check. The export contains the theorem roots listed in [roots.txt](formal/six/lean/roots.txt) and their dependencies.

To repeat the two kernel checks, put `leanexport`, `lean4lean` and `leanchecker-paranoid` on your path. From the completed build in `formal/six/lean/`, run `lake env bash replay.sh`. The script exports the declarations once and passes the same file to both checkers. It checks which axioms occur in that export. The checks cover the Lean declarations. They do not compare the text of the manuscript with those declarations.
