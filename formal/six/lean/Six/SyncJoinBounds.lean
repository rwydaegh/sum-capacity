import Six.SyncJoinClocks
import Six.SyncJoinMarginal

/-! Dimension-free estimates for the actual fast profile and the
physical displacement and marginal costs. -/

noncomputable section
namespace Six.SyncJoin.Setup
open MeasureTheory ProbabilityTheory Letters Letters.Channel Real Sync SyncGradient
  SyncSeparation Finset

variable {n m : ℕ} (s : Setup n m) (lam : ℝ) (Z : Word (n+m))

/-- Uniform scalar bounds on the central interval. -/
structure Band where
  σ : ℝ
  S : ℝ
  ratio : ℝ
  ε : ℝ
  speed : ℝ
  ρ : ℝ
  M : ℝ
  ρ₀ : ℝ
  P : ℝ
  hσ : 0 < σ
  hσ1 : σ ≤ 1
  hS : 0 ≤ S
  hr : 1 ≤ ratio
  he : 0 < ε
  he1 : ε ≤ 1/10
  hv : 0 ≤ speed
  hv2 : speed ≤ 2
  hρ : 0 ≤ ρ
  hρ₀ : 0 < ρ₀
  hP : 0 ≤ P
  gap : (1+ε)^2*ratio*ρ < 1-ε

namespace Band
variable (c : Band)
def cap := 2*max c.ρ c.M
def δ := 1-c.ε-(1+c.ε)^2*c.ratio*c.ρ
def B := (1+c.ε)^2*(c.S/c.σ)
def K := SyncWeighted.cost c.σ c.S c.cap c.ε
def lowRate := c.P/c.δ^2 * (2*c.δ*c.B + (2*c.δ*c.K+c.K^2))
def fastRate := SyncWeighted.highCost c.σ c.S c.cap c.ε c.ρ₀ * (volume.real J + 1)

theorem cap_nn : 0 ≤ c.cap :=
  mul_nonneg zero_le_two (c.hρ.trans (le_max_left _ _))
theorem δ_pos : 0 < c.δ := sub_pos.mpr c.gap
theorem B_nn : 0 ≤ c.B := mul_nonneg (sq_nonneg _) (div_nonneg c.hS c.hσ.le)
theorem K_nn : 0 ≤ c.K := SyncWeighted.cost_nonneg c.hσ c.hS c.cap_nn c.he
end Band

structure Range (c : Band) : Prop where
  early : s.early
  weight : ∀ i, 1 ≤ s.a i ∧ s.a i ≤ c.P
  start : ∀ w ∈ J, ∀ j, c.σ ≤ s.oppositeHeat lam w j
  stop : ∀ w ∈ J, ∀ j, s.oppositeHeat lam w j ≤ c.S
  ratio : ∀ w ∈ J, ∀ i ∈ lows n m, ∀ j ∈ lows n m,
    s.oppositeHeat lam w i / s.oppositeHeat lam w j ≤ c.ratio
  floor : ∀ w ∈ J, ∀ j, c.speed ≤ s.rates lam w j
  spread : ∀ w ∈ J, ∀ j, 2*c.speed-s.rates lam w j ∈ Set.Icc (1-c.ε) (1+c.ε)
  acceleration : ∀ w ∈ J, lam*bump w ≤ 1/10

structure Geometry (c : Band) : Prop where
  low : CovLe (axes (n+m)) Z.p Z.X (lows n m) c.ρ
  high : CovLe (axes (n+m)) Z.p Z.X (highs n m) c.M
  lower : ∀ i ∈ highs n m, c.ρ₀ ≤ C (axes (n+m)) Z.p Z.X i i
  diagonal : ∀ i ∈ highs n m, ∀ j ∈ highs n m, j ≠ i → C (axes (n+m)) Z.p Z.X i j = 0

theorem wordCov_nn : 0 ≤ s.wordCov Z := by
  unfold wordCov SyncComplement.cross
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

variable {s lam Z} {c : Band} (h : s.Range lam c) (g : Geometry (n := n) (m := m) Z c)

include h g in
theorem low_bound :
    SyncLabel.power s.L Z ≤ c.lowRate * (s.wordCov Z + s.variance lam Z) := by
  have hw (i) (hi : i ∈ lows n m) : 1 ≤ s.weight i ∧ s.weight i ≤ c.P := by
    obtain ⟨j,_,rfl⟩ := mem_map.mp hi
    change 1 ≤ s.weight (Fin.castAdd m j) ∧ s.weight (Fin.castAdd m j) ≤ _
    rw [weight,cat_left]
    exact h.weight j
  have hl := low_power (axes (n+m)) Z.p Z.X
    (s.oppositeHeat lam) (s.rates lam) s.weight Z.centered
    (split_axes n m).1 (split_axes n m).2 g.low g.high c.hρ c.hP hw
    c.hσ c.hσ1 c.hS c.hr c.he (by linarith only [c.he1]) c.gap c.hv c.hv2
    (s.heat_deriv lam h.early) h.start h.stop h.ratio h.floor h.spread (s.rates_cont lam h.early)
  dsimp only at hl
  rw [low_power_eq, cross_eq] at hl
  let L := ∑ i ∈ lows n m, ∫ w in J, η (axes (n+m)) Z.p Z.X (s.oppositeHeat lam w) i
  change _ ≤ c.P/c.δ^2*(2*c.δ*c.B*s.wordCov Z+(2*c.δ*c.K+c.K^2)*L) at hl
  have hL : L ≤ s.variance lam Z := s.variance_bound lam Z _
  have h₁ := c.δ_pos
  have h₂ := c.K_nn
  have h₃ := c.B_nn
  refine hl.trans ?_
  rw [Band.lowRate, mul_assoc (c.P/c.δ^2)]
  apply mul_le_mul_of_nonneg_left _ (div_nonneg c.hP (sq_nonneg _))
  have ha : 0 ≤ 2*c.δ*c.B := by positivity
  have hb : 0 ≤ 2*c.δ*c.K+c.K^2 := by positivity
  linarith only [mul_le_mul_of_nonneg_left hL hb,
    mul_nonneg ha (s.variance_nn lam Z),mul_nonneg hb (s.wordCov_nn Z)]

include h g in
theorem fast_bound :
    ∀ x ∈ J, ∀ y ∈ J, x < y →
      s.quick lam Z y ≤ exp (-(9/10)*(y-x)) * s.quick lam Z x +
        c.fastRate*(s.wordCov Z + s.variance lam Z) := by
  have hc := cov_union (axes (n+m)) Z.p Z.X g.low g.high (split_axes n m).1
  rw [(split_axes n m).2] at hc
  exact fast_decay (axes (n+m)) Z.p Z.X (s.oppositeHeat lam) (highs n m) (s.rates lam)
    (lows n m) Z.centered (split_axes n m).1 (split_axes n m).2 c.hσ c.hσ1 c.hS
    c.cap_nn hc c.hρ₀ g.lower g.diagonal c.he c.he1 c.hv c.hv2 (s.heat_deriv lam h.early)
    h.start h.stop h.floor h.spread (s.rates_cont lam h.early)
    (s.opposite_cross Z (fun i => (h.weight i).1)) (s.variance_bound lam Z _) le_rfl

theorem marginal_bound (s : Setup n m) (lam : ℝ) (Z : Word (n+m)) :
    marginal Z.p.dist (sndMap n m ∘ Z.X) 1 1.6 ≤ s.quick lam Z 0 / 2 := by
  rw [quick, fast, high_sum]
  exact marginal_fast Z.p Z.X (s.oppositeHeat lam 0) (s.high_zero lam)

end Six.SyncJoin.Setup
