import Six.SyncJoinParameters

/-! Additional scalar comparisons used in the disclosure probe and
in continuation from the heated reading to the hot observation. -/

noncomputable section
namespace Six.SyncJoin.Setup
open MeasureTheory ProbabilityTheory Letters Letters.Channel Real Sync SyncGradient
  SyncComplement SyncSeparation Set

variable {n m : ℕ} (s : Setup n m) {b : Base} {r : Margin b}
  {ε : ℝ} (a : Accuracy r ε)

structure Bounds (S : Finset (Fin (n+m))) (P β δ A M C : ℝ) (I : Set ℝ)
    (g : ℝ → ℝ) (σ : ℝ) : Prop extends s.Parameters a S P β δ A M C I g where
  power : 0 < P
  probe_strict : 0 < δ
  upper_strict : 0 < M
  lower_strict : 0 < σ
  beta : 1 ≤ β
  noisy : 2*(M/σ) ≤ β
  cheap : a.K + 7*(M/σ) ≤ δ*√β
  large : ∀ i, 2 ≤ s.a i
  direct : ∀ w ∈ I, ∀ i, s.directHeat r.lam w i ≤ M
  opposite : ∀ w ∈ I, ∀ i, σ ≤ s.oppositeHeat r.lam w i
  hot : ∀ w ∈ I, ∃ k u : ℝ,
    let K := s.directHeat r.lam w
    let O := s.oppositeHeat r.lam w
    let V := cat (fun _ : Fin n => (0:ℝ)) (fun _ : Fin m => u^2)
    0 < k ∧ k ≤ 1 ∧ 0 ≤ g w ∧ 0 ≤ u ∧
    (∀ i ∈ S, K i = k) ∧
    (∀ i ∈ S, (s.run r.lam i).h w = K i / P) ∧
    (∀ i ∈ S, (s.run r.lam i).rate w * K i = g w) ∧
    (∀ i : Fin m, K (Fin.natAdd n i) / O (Fin.natAdd n i) = u^2) ∧
    (∀ i : Fin n, K (Fin.castAdd m i)/O (Fin.castAdd m i) ≤ C*s.a i) ∧
    2.6*u^2 ≤ C ∧
    (∀ i, 1.6*V i ≤ K i + β) ∧
    (∀ i, K i + β + V i + 1 ≤ 3*β)

end Six.SyncJoin.Setup
