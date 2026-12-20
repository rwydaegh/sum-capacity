import Six.SyncJoinCov
import Six.SyncJoinCosts

/-! The finite comparison after the auxiliary label has been eliminated.
Only the projected loss and the complement estimates concern the
residual path. All the quantities outside that path are fixed by the
original pair of words. -/

noncomputable section
namespace Six.SyncJoin.Setup
open MeasureTheory ProbabilityTheory Letters Letters.Channel Real Sync SyncComplement

variable {n m : ℕ} (s : Setup n m) {b : Base} {r : Margin b}
  {ε : ℝ} (a : Accuracy r ε) {P H W κ u : ℝ}

def path (hs : ∀ i, AxisBound r (s.L i)) (X Z : Word (n+m)) : Path r where
  n := n+m
  L := s.L
  X := X
  Z := Z
  d := s.d
  q := s.q
  hd := s.hd
  hdq := s.hdq
  scale := hs

theorem residual_high (Z : Word (n+m)) {α : Type} [Fintype α] (l : Label.Split Z.p α) :
    right (n := n) (m := m) (SyncLabel.residual s.L Z l) =
      fun ai => right (n := n) (m := m) Z ai.2 := by
  funext ai
  ext j
  change Z.X ai.2 (Fin.natAdd n j) - SyncLabel.mask (s.L (Fin.natAdd n j)) *
    Z.μ l ai.1 (Fin.natAdd n j) = Z.X ai.2 (Fin.natAdd n j)
  rw [L, cat_right, SyncLabel.mask, zero_mul, sub_zero]

theorem residual_cov (Z : Word (n+m)) {α : Type} [Fintype α] (l : Label.Split Z.p α)
    (hl : SyncLabel.Bounds s.L Z l a.K)
    (hw : SyncGradient.CovLe (axes m) Z.p (right (n := n) (m := m) Z) Finset.univ b.K₀) :
    s.wordCov (SyncLabel.residual s.L Z l) ≤ 2*s.wordCov Z +
      2*b.K₀*(SyncLabel.power s.L Z - SyncLabel.power s.L (SyncLabel.residual s.L Z l)) := by
  unfold wordCov
  rw [residual_high]
  exact hl.cross_bound (axes m) _ b.hK hw

/-- The outstanding analytic estimates for the residual path. The
displacement power, covariance, signed integral and full loss are
computed from the same words. -/
structure Projection (hs : ∀ i, AxisBound r (s.L i)) (X Z : Word (n+m)) (P H W : ℝ) where
  x : SyncComplement.Split
  I : ℝ
  control : Control a x
  signed : (s.path hs X Z).signed = x.A
  orthogonal : (s.path hs X Z).loss = x.L₀+x.L₁
  energy : x.E = SyncLabel.power s.L Z
  covariance : x.U = s.wordCov Z
  marginal : x.W = W
  gain : (1-a.δ')*H/P*I - a.δ'*(x.E+x.W) ≤ x.L₁
  window : 1-ε/4 ≤ I

def Projected (hs : ∀ i, AxisBound r (s.L i)) (X Z : Word (n+m)) (P H W : ℝ) : Prop :=
  ∀ (α : Type) [Fintype α] (l : Label.Split Z.p α),
    Fintype.card α ≤ Fintype.card Z.I+1 → SyncLabel.Bounds s.L Z l a.K →
    Nonempty (s.Projection a hs X (SyncLabel.residual s.L Z l) P H W)

theorem finite (hs : ∀ i, AxisBound r (s.L i)) (X Z : Word (n+m)) (hp : 0 < P) (hh : 0 ≤ H)
    (hc : κ/u^2 ≤ r.c₀/8)
    (hw : SyncGradient.CovLe (axes m) Z.p (right (n := n) (m := m) Z) Finset.univ b.K₀)
    (h : s.Projected a hs X Z P H W) :
    Nonempty (Witness a
      (startingEntropy s.hd s.hdq r.lam s.L X Z + κ*SyncLabel.power s.L Z/u^2)
      (endingEntropy s.hd s.hdq r.lam s.L X) P H (SyncLabel.power s.L Z) (s.wordCov Z) W) := by
  obtain ⟨α, _, l, hcard, hl⟩ := SyncLabel.exists_bounds s.L Z a.hK
  obtain ⟨t⟩ := h α l hcard hl
  refine ⟨⟨s.path hs X (SyncLabel.residual s.L Z l), t.x,
    startingEntropy s.hd s.hdq r.lam s.L X Z, u, κ, t.I, t.control,
    t.signed, t.orthogonal, t.energy, t.marginal, hp, hh, ?_, ?_, le_rfl, hc,
    hl.label X s.hd s.hdq r.lam, le_rfl, t.gain, t.window⟩⟩
  · rw [t.energy]
    exact hl.centered
  · rw [t.covariance, t.energy]
    exact s.residual_cov a Z l hl hw

end Six.SyncJoin.Setup
