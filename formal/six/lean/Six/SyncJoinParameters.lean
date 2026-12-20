import Six.SyncJoinUniform

/-! Numerical choices for the score test on a compact window. The
first margin and the coefficients of the derivative estimate were
chosen earlier, independently of this interval. -/

noncomputable section
namespace Six.SyncJoin.Setup
open MeasureTheory ProbabilityTheory Letters Letters.Channel Real Sync SyncGradient
  SyncComplement SyncSeparation Set

variable {n m : ℕ} (s : Setup n m) {b : Base} {r : Margin b}
  {ε : ℝ} (a : Accuracy r ε)

/-- A is an upper bound on the weighted squared displacement
coefficient. M bounds the direct heats on the central interval.
C pays for continuation to the common hot noise. -/
structure Parameters (S : Finset (Fin (n+m))) (P β δ A M C : ℝ)
    (I : Set ℝ) (g : ℝ → ℝ) : Prop where
  positive : 0 < β
  probe_pos : 0 ≤ δ
  weight_pos : 0 ≤ A
  direct_pos : 0 ≤ M
  interval : MeasurableSet I
  finite : volume I ≠ (⊤ : ENNReal)
  inside : I ⊆ s.span
  covers : wide ⊆ I
  low : S ⊆ lows n m
  heat : ∀ w ∈ J, ∀ i, s.directHeat r.lam w i ≤ M
  weight : ∀ w ∈ I, ∀ i : Fin n, Fin.castAdd m i ∈ S →
    let j := Fin.castAdd m i
    let u := s.oppositeHeat r.lam w j
    let v := (s.run r.lam j).h w
    (s.run r.lam j).rate w * (u-v)^2 / (s.a i*u) ≤ A
  small : A * δ * volume.real I ≤ a.δ'^2/2
  central : 200*δ + 2000*M/β ≤ a.δ/6
  integrable : IntegrableOn g I
  window : 1-ε/4 ≤ ∫ w in I, g w
  reference : (1-a.δ')*((∫ w in I, g w)/P)*C ≤ a.δ'/2

end Six.SyncJoin.Setup
