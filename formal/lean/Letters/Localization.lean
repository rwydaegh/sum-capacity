import Letters.Comparison
import Letters.Projection
import Letters.Sharp
import Letters.Standard
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.InformationTheory.KullbackLeibler.Basic
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Uniform localization of high-price states. The powers in a single public
state can exceed either budget. All cutoffs below are independent of the state.
The scalar estimate uses upper bounds on the rows and the affine identity.
For the covariance estimate, Gaussian tilts turn the two output divergences
into inequalities on directional second moments. -/
noncomputable section

namespace Letters.Localization

open Real Price Sharp Filter
open scoped RealInnerProductSpace Topology

variable {g η P Q p q S T D e₁ e₂ Δ : ℝ}

/-- The tangent at the budget powers, evaluated at state powers p and q. -/
def Λ (g P Q p q : ℝ) :=
  4 * Comparison.ref g P Q + (p - P + g * (q - Q)) / B₁ g P Q +
    (g * (p - P) + q - Q) / B₂ g P Q

theorem affine_form (g P Q p q : ℝ) :
    Λ g P Q p q = 4 * Comparison.ref g P Q +
      ((B₁ g P Q)⁻¹ + g / B₂ g P Q) * (p - P) +
      (g / B₁ g P Q + (B₂ g P Q)⁻¹) * (q - Q) := by
  unfold Λ
  ring

theorem affine_ratios (hB₁ : 0 < B₁ g P Q) (hB₂ : 0 < B₂ g P Q) :
    Λ g P Q p q = 4 * Comparison.ref g P Q +
      (B₁ g p q / B₁ g P Q - 1) + (B₂ g p q / B₂ g P Q - 1) := by
  have he₁ : p - P + g * (q - Q) = B₁ g p q - B₁ g P Q := by unfold B₁; ring
  have he₂ : g * (p - P) + q - Q = B₂ g p q - B₂ g P Q := by unfold B₂; ring
  rw [Λ, he₁, he₂, sub_div, sub_div, div_self hB₁.ne', div_self hB₂.ne']

theorem slopes_pos (hg : 0 < g) (hP : 0 ≤ P) (hQ : 0 ≤ Q) :
    0 < (B₁ g P Q)⁻¹ + g / B₂ g P Q ∧
    0 < g / B₁ g P Q + (B₂ g P Q)⁻¹ := by
  unfold B₁ B₂
  constructor <;> positivity

def R (g η : ℝ) := 2 * (|γ g η| + m g η)
def Z (g : ℝ) := 6 * (1 + L g + 3 * log 18)
def lossCoeff (g η : ℝ) := 5 * C g + R g η * (1 + log (Z g))

/-- The state-independent size conditions on the budgets. -/
structure Large (g η P Q : ℝ) : Prop where
  qpos : 0 < Q
  ordered : Q ≤ P
  pone : 1 ≤ P
  logP : 1 ≤ log P
  cutoff : 5 * C g ≤ P
  tilt : R g η * log P ≤ Q

/-- Only one-sided row bounds are needed because γ is negative and m positive. -/
structure State (g η P Q p q S T D e₁ e₂ Δ : ℝ) : Prop where
  hp : 0 ≤ p
  hq : 0 ≤ q
  hS : 0 ≤ S
  hT : 0 ≤ T
  capS : S ≤ 2 * log (1 + p + q)
  capD : D ≤ 2 * log (1 + p + q)
  capSum : S + T ≤ 2 * log (1 + p + q) + L g
  affine : S + T = Λ g P Q p q - e₁ - e₂ - Δ
  high : Λ g P Q p q - 5 * C g / P ≤ F g η Q S T D

theorem R_pos (hg : 0 < g) (hg1 : g < 1) (hη : 0 ≤ η) : 0 < R g η :=
  mul_pos (by norm_num) (add_pos_of_nonneg_of_pos (abs_nonneg _) (m_pos hg hg1 hη))

theorem Z_ge_one (hg : 0 < g) (hg1 : g < 1) : 1 ≤ Z g := by
  unfold Z
  linarith [L_pos hg hg1, log_nonneg (by norm_num : (1:ℝ) ≤ 18)]

theorem lossCoeff_pos (hg : 0 < g) (hg1 : g < 1) (hη : 0 ≤ η) :
    0 < lossCoeff g η := by
  have hc := C_pos hg hg1
  have hr := R_pos hg hg1 hη
  have hz := log_nonneg (Z_ge_one hg hg1)
  unfold lossCoeff
  positivity

theorem budget_caps (hg1 : g < 1) (b : Large g η P Q) :
    B₁ g P Q ≤ 3 * P ∧ B₂ g P Q ≤ 3 * P := by
  unfold B₁ B₂
  have hP := b.qpos.trans_le b.ordered
  constructor
  · linarith only [b.pone, b.ordered, mul_le_mul_of_nonneg_right hg1.le b.qpos.le]
  · linarith only [b.pone, b.ordered, mul_le_mul_of_nonneg_right hg1.le hP.le]

/-- The two state variances together dominate 1 + p + q. The gain cancels
from the constant in the logarithmic lower bound through L = -log g. -/
theorem affine_lower (hg : 0 < g) (hg1 : g < 1) (b : Large g η P Q)
    (hp : 0 ≤ p) (hq : 0 ≤ q) :
    2 * log P - 2 + (1 + p + q) / P / 3 ≤ Λ g P Q p q := by
  have hQ := b.qpos
  have hP := hQ.trans_le b.ordered
  have hb₁ : P ≤ B₁ g P Q := by unfold B₁; linarith [mul_pos hg hQ]
  have hb₂ : g * P ≤ B₂ g P Q := by unfold B₂; linarith
  have h₁ := log_le_log hP hb₁
  have h₂ := log_le_log (mul_pos hg hP) hb₂
  rw [log_mul hg.ne' hP.ne'] at h₂
  have hu : 2 * log P ≤ 4 * Comparison.ref g P Q := by
    change 2 * log P ≤ 4 * ((log (B₁ g P Q) + log (B₂ g P Q) + L g) / 4)
    unfold L
    linarith only [h₁, h₂]
  have hB₁ := hP.trans_le hb₁
  have hB₂ := (mul_pos hg hP).trans_le hb₂
  obtain ⟨hc₁,hc₂⟩ := budget_caps hg1 b
  have ht : (1 + p + q) / P / 3 ≤ B₁ g p q / B₁ g P Q + B₂ g p q / B₂ g P Q := by
    rw [← div_mul_eq_div_div_swap]
    calc
      _ ≤ (B₁ g p q + B₂ g p q) / (3 * P) := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        unfold B₁ B₂
        linarith only [mul_nonneg hg.le hp, mul_nonneg hg.le hq]
      _ ≤ _ := by
        rw [add_div]
        exact add_le_add (div_le_div_of_nonneg_left (by unfold B₁; positivity) hB₁ hc₁)
          (div_le_div_of_nonneg_left (by unfold B₂; positivity) hB₂ hc₂)
  rw [affine_ratios hB₁ hB₂]
  linarith only [hu, ht]

theorem price_shift (hg : 0 < g) (hg1 : g < 1) (hη : 0 ≤ η) (hQ : 0 < Q)
    (s : State g η P Q p q S T D e₁ e₂ Δ) :
    F g η Q S T D ≤ S + T + R g η * log (1 + p + q) / Q := by
  have ht : -(2 * log (1 + p + q)) ≤ T - S := by linarith only [s.hT, s.capS]
  have hd : D - S ≤ 2 * log (1 + p + q) := by linarith only [s.hS, s.capD]
  have hγ := γ_neg hg hg1 hη
  unfold F R
  rw [abs_of_neg hγ]
  refine add_le_add le_rfl (div_le_div_of_nonneg_right ?_ hQ.le)
  linarith only [mul_le_mul_of_nonpos_left ht hγ.le,
    mul_le_mul_of_nonneg_left hd (m_pos hg hg1 hη).le]

/-- For z ≥ 1 the price correction is at most 1 + log z. A tangent at 18
then absorbs half the linear lower bound z/3. -/
theorem power_bound (hg : 0 < g) (hg1 : g < 1) (hη : 0 ≤ η) (b : Large g η P Q)
    (s : State g η P Q p q S T D e₁ e₂ Δ) : (1 + p + q) / P ≤ Z g := by
  let z := (1 + p + q) / P
  rcases le_total z 1 with hz | hz
  · exact hz.trans (Z_ge_one hg hg1)
  have hP := b.qpos.trans_le b.ordered
  have hX : 0 < 1 + p + q := by linarith only [s.hp,s.hq]
  have hid : log (1 + p + q) = log P + log z := by
    rw [show z = (1 + p + q) / P from rfl, log_div hX.ne' hP.ne']
    ring
  have hr : R g η ≤ Q := (le_mul_of_one_le_right (R_pos hg hg1 hη).le b.logP).trans b.tilt
  have ht : R g η * log (1 + p + q) / Q ≤ 1 + log z := by
    rw [hid, div_le_iff₀ b.qpos]
    linarith only [b.tilt, mul_le_mul_of_nonneg_right hr (log_nonneg hz)]
  have he : z / 3 ≤ 4 + L g + 3 * log z := by
    have hl : 2 * log P - 2 + z / 3 ≤ Λ g P Q p q := affine_lower hg hg1 b s.hp s.hq
    linarith only [hl, (div_le_one hP).mpr b.cutoff, s.high, price_shift hg hg1 hη b.qpos s,
      ht, s.capSum, hid]
  have hz' := zero_lt_one.trans_le hz
  have hlog := log_le_sub_one_of_pos (show 0 < z / 18 by positivity)
  rw [log_div hz'.ne' (by norm_num)] at hlog
  change z ≤ 6 * (1 + L g + 3 * log 18)
  linarith only [he, hlog]

/-- Uniform in the state, including states with one or both powers above
budget. No sign hypothesis on the three individual losses is needed here. -/
theorem localization (hg : 0 < g) (hg1 : g < 1) (hη : 0 ≤ η) (b : Large g η P Q)
    (s : State g η P Q p q S T D e₁ e₂ Δ) :
    e₁ + e₂ + Δ ≤ lossCoeff g η * log P / Q := by
  have hQ := b.qpos
  have hP := hQ.trans_le b.ordered
  have hX : 0 < 1 + p + q := by linarith only [s.hp,s.hq]
  have hz := log_le_log (div_pos hX hP) (power_bound hg hg1 hη b s)
  rw [log_div hX.ne' hP.ne'] at hz
  have hlog : log (1 + p + q) ≤ (1 + log (Z g)) * log P := by
    linarith only [hz, le_mul_of_one_le_right (log_nonneg (Z_ge_one hg hg1)) b.logP]
  have hc : 0 ≤ 5 * C g := mul_nonneg (by norm_num) (C_pos hg hg1).le
  have ht := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hlog (R_pos hg hg1 hη).le) hQ.le
  have ha := (div_le_div_of_nonneg_left hc hQ b.ordered).trans
    (div_le_div_of_nonneg_right (le_mul_of_one_le_right hc b.logP) hQ.le)
  unfold lossCoeff
  linear_combination s.high + price_shift hg hg1 hη hQ s + ht + ha + s.affine

/-- Projected variance relative to the Gaussian reference. The second
inequality is the scalar consequence of data processing and maximum entropy. -/
structure Projected (out budget ε : ℝ) : Prop where
  pos : 0 < out / budget
  kl : out / budget - 1 - log (out / budget) ≤ ε

/-- Applying the log tangent to √v controls the distance to one without
having to assume any a priori compact interval for v. -/
theorem variance_bound {v ε : ℝ} (hv : 0 < v) (h : v - 1 - log v ≤ ε) (he : ε ≤ 1) :
    |v - 1| ≤ 3 * √ε := by
  have ht := log_le_sub_one_of_pos (sqrt_pos.mpr hv)
  rw [log_sqrt hv.le] at ht
  have hd : (√v - 1)^2 ≤ ε := by linarith only [sq_sqrt hv.le, ht, h]
  have hu : √v + 1 ≤ 3 := by
    have hu' := le_sqrt_of_sq_le hd
    linarith only [hu', sqrt_le_sqrt he, sqrt_one]
  rw [show v - 1 = (√v - 1) * (√v + 1) by linarith [sq_sqrt hv.le],
    abs_mul, abs_of_pos (show 0 < √v + 1 by positivity), mul_comm (3:ℝ)]
  exact mul_le_mul (abs_le_sqrt hd) hu (by positivity) (sqrt_nonneg _)

theorem Projected.error {out budget ε E : ℝ} (h : Projected out budget ε)
    (hb : 0 < budget) (hc : budget ≤ 3 * P) (hε : ε ≤ E) (he : E ≤ 1) :
    |out - budget| ≤ 9 * P * √E := by
  have hv := variance_bound h.pos (h.kl.trans hε) he
  rw [show out - budget = budget * (out / budget - 1) by
    rw [mul_sub, mul_div_cancel₀ _ hb.ne', mul_one], abs_mul, abs_of_pos hb]
  calc
    _ ≤ 3 * P * (3 * √E) := mul_le_mul hc hv (abs_nonneg _) (hb.le.trans hc)
    _ = _ := by ring

/-- Eliminate y. The factor 1 + g from the two absolute errors cancels
the same factor in the determinant 1 - g². -/
theorem invert {x y a : ℝ} (hg : 0 < g) (hg1 : g < 1)
    (hx : |x + g * y| ≤ a) (hy : |y + g * x| ≤ a) : |x| ≤ a / (1 - g) := by
  have hid : x + g * y - g * (y + g * x) = (1 + g) * (1 - g) * x := by ring
  have h := abs_sub (x + g * y) (g * (y + g * x))
  rw [hid, abs_mul, abs_of_pos (mul_pos (by positivity) (sub_pos.mpr hg1)),
    abs_mul, abs_of_pos hg] at h
  apply (le_div_iff₀ (sub_pos.mpr hg1)).mpr
  apply (mul_le_mul_iff_right₀ (show 0 < 1 + g by positivity)).mp
  linarith only [h, hx, mul_le_mul_of_nonneg_left hy hg.le]

/-- In a unit direction x and y denote the two input variances. -/
theorem direction {x y ε₁ ε₂ E : ℝ} (hg : 0 < g) (hg1 : g < 1) (b : Large g η P Q)
    (h₁ : Projected (B₁ g x y) (B₁ g P Q) ε₁) (h₂ : Projected (B₂ g x y) (B₂ g P Q) ε₂)
    (he₁ : ε₁ ≤ E) (he₂ : ε₂ ≤ E) (he : E ≤ 1) :
    |x - P| ≤ 9 * P * √E / (1 - g) ∧ |y - Q| ≤ 9 * P * √E / (1 - g) := by
  have hQ := b.qpos
  have hP := hQ.trans_le b.ordered
  obtain ⟨hc₁,hc₂⟩ := budget_caps hg1 b
  have hx := h₁.error (by unfold B₁; positivity) hc₁ he₁ he
  have hy := h₂.error (by unfold B₂; positivity) hc₂ he₂ he
  rw [show B₁ g x y - B₁ g P Q = x - P + g * (y - Q) by unfold B₁; ring] at hx
  rw [show B₂ g x y - B₂ g P Q = y - Q + g * (x - P) by unfold B₂; ring] at hy
  exact ⟨invert hg hg1 hx hy, invert hg hg1 hy hx⟩

section Operators

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The factor 1/power converts an absolute variance error to an error
for the normalized covariance. This also covers the zero vector space. -/
theorem op_bound {X : V →L[ℝ] V} {power a : ℝ} (hs : X.IsSymmetric)
    (hp : 0 < power) (ha : 0 ≤ a)
    (h : ∀ u : V, ‖u‖ = 1 → |⟪X u, u⟫ - power| ≤ a) :
    ‖power⁻¹ • X - ContinuousLinearMap.id ℝ V‖ ≤ a / power := by
  let T := power⁻¹ • X - ContinuousLinearMap.id ℝ V
  have hT : T.IsSymmetric := by
    intro x y
    change ⟪T x, y⟫ = ⟪x, T y⟫
    simp only [T, sub_apply, smul_apply,
      ContinuousLinearMap.id_apply, inner_sub_left, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right, hs.apply_clm x y]
  rw [T.norm_eq_iSup_rayleighQuotient hT]
  apply ciSup_le
  intro u
  by_cases hu : u = 0
  · rw [hu, T.rayleighQuotient_apply_zero, abs_zero]
    exact div_nonneg ha hp.le
  let w := ‖u‖⁻¹ • u
  have hw : ‖w‖ = 1 := by
    rw [show w = ‖u‖⁻¹ • u from rfl, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hu)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu)]
  rw [← T.rayleigh_smul u (inv_ne_zero (norm_ne_zero_iff.mpr hu))]
  change |T.rayleighQuotient w| ≤ a / power
  have hid : T.rayleighQuotient w = (⟪X w, w⟫ - power) / power := by
    simp only [ContinuousLinearMap.rayleighQuotient, ContinuousLinearMap.reApplyInnerSelf_apply,
      T, sub_apply, smul_apply,
      ContinuousLinearMap.id_apply, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      hw, one_pow, div_one, RCLike.re_to_real]
    rw [sub_div, div_self hp.ne', div_eq_inv_mul]
  rw [hid, abs_div, abs_of_pos hp]
  exact div_le_div_of_nonneg_right (h w hw) hp.le

/-- The projection estimates are required for every unit vector, and the
two operator norms can be attained in different directions. -/
structure Projections (g P Q ε₁ ε₂ : ℝ) (X Y : V →L[ℝ] V) : Prop where
  symm₁ : X.IsSymmetric
  symm₂ : Y.IsSymmetric
  bound : ∀ u : V, ‖u‖ = 1 →
    Projected (B₁ g ⟪X u, u⟫ ⟪Y u, u⟫) (B₁ g P Q) ε₁ ∧
    Projected (B₂ g ⟪X u, u⟫ ⟪Y u, u⟫) (B₂ g P Q) ε₂

theorem covariance_bound {X Y : V →L[ℝ] V} {ε₁ ε₂ E : ℝ}
    (hg : 0 < g) (hg1 : g < 1) (b : Large g η P Q)
    (pr : Projections g P Q ε₁ ε₂ X Y)
    (he₁ : ε₁ ≤ E) (he₂ : ε₂ ≤ E) (he : E ≤ 1) :
    ‖P⁻¹ • X - ContinuousLinearMap.id ℝ V‖ + ‖Q⁻¹ • Y - ContinuousLinearMap.id ℝ V‖ ≤
      18 / (1 - g) * (P / Q) * √E := by
  have hQ := b.qpos
  have hP := hQ.trans_le b.ordered
  have ha : 0 ≤ 9 * P * √E / (1 - g) := div_nonneg (by positivity) (sub_pos.mpr hg1).le
  have hdir (u : V) (hu : ‖u‖ = 1) :=
    direction hg hg1 b (pr.bound u hu).1 (pr.bound u hu).2 he₁ he₂ he
  have hx := op_bound pr.symm₁ hP ha (fun u hu => (hdir u hu).1)
  have hy := op_bound pr.symm₂ hQ ha (fun u hu => (hdir u hu).2)
  refine (add_le_add (hx.trans (div_le_div_of_nonneg_left ha hQ b.ordered)) hy).trans ?_
  exact le_of_eq (by ring)

end Operators

/-- Uniform envelope for n times each loss. We use only n ≤ K here. -/
def envelope (g η : ℝ) (K : ℕ) (P Q : ℝ) := (K : ℝ) * (lossCoeff g η * log P / Q)

structure Regime (g η : ℝ) (K : ℕ) (P Q : ℝ) : Prop extends Large g η P Q where
  small : envelope g η K P Q ≤ 1
  divergence : envelope g η K P Q ≤ P ^ (-(1:ℝ) / 2)
  covariance : 18 / (1 - g) * (P / Q) * √(envelope g η K P Q) ≤ P ^ (-(9:ℝ) / 20)

private theorem log_budget (K : ℕ) (a : ℝ) :
    ∀ᶠ N : ℕ in atTop, a * log (Comparison.P K N) ≤ N := by
  have hn := tendsto_natCast_atTop_atTop (R := ℝ)
  have ht := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hn).const_mul (a * K)
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds zero_lt_one), eventually_gt_atTop 0] with N h hN
  change a * K * (log (N : ℝ) / N) < 1 at h
  rw [← mul_div_assoc, div_lt_one (by positivity)] at h
  rw [Comparison.P, log_pow, ← mul_assoc]
  exact h.le

private theorem powers {K N : ℕ} (hK : 60 ≤ K) (hN : (1:ℝ) ≤ N) :
    (N : ℝ) / Comparison.Q K N ≤ (Comparison.P K N) ^ (-(1:ℝ) / 2) ∧
    (N : ℝ) * N * √((N:ℝ) / Comparison.Q K N) ≤
      (Comparison.P K N) ^ (-(9:ℝ) / 20) := by
  have hn := zero_lt_one.trans_le hN
  have hk : (60:ℝ) ≤ K := by exact_mod_cast hK
  have he : (N : ℝ) / Comparison.Q K N = (N : ℝ) ^ (2 - (K:ℝ)) := by
    rw [show 2 - (K:ℝ) = 1 - ((K - 1 : ℕ) : ℝ) by
      rw [Nat.cast_sub (by omega : 1 ≤ K), Nat.cast_one]; ring,
      rpow_sub_natCast hn.ne', rpow_one]
    rfl
  rw [he, Comparison.P, ← rpow_natCast_mul hn.le, ← rpow_natCast_mul hn.le,
    sqrt_eq_rpow, ← rpow_mul hn.le, mul_comm ((N:ℝ) * N), ← mul_assoc,
    ← rpow_add_one hn.ne', ← rpow_add_one hn.ne']
  constructor <;> apply rpow_le_rpow_of_exponent_le hN <;> linarith only [hk]

/-- At fixed g and η the thresholds do not depend on the input law,
the dimension n ≤ K, or the choice of direction. K ≥ 60 suffices here. -/
theorem eventually_regime {K : ℕ} (η : ℝ) (hK : 60 ≤ K) :
    ∀ᶠ N : ℕ in atTop, Regime g η K (Comparison.P K N) (Comparison.Q K N) := by
  have hn := tendsto_natCast_atTop_atTop (R := ℝ)
  have hp : Tendsto (Comparison.P K) atTop atTop :=
    (tendsto_pow_atTop (by omega : K ≠ 0)).comp hn
  filter_upwards [hn.eventually (eventually_ge_atTop 1),
    hn.eventually (eventually_ge_atTop (18 / (1 - g))),
    hp.eventually (eventually_ge_atTop (5 * C g)),
    (tendsto_log_atTop.comp hp).eventually (eventually_ge_atTop 1),
    log_budget K (R g η), log_budget K (K * lossCoeff g η)] with N hN hC hc hl hr he
  let p := Comparison.P K N
  let q := Comparison.Q K N
  have hn' := zero_lt_one.trans_le hN
  have hq : (N : ℝ) ≤ q := by
    change (N : ℝ) ≤ (N : ℝ) ^ (K - 1)
    exact le_self_pow₀ hN (by omega)
  have hq' := hn'.trans_le hq
  have hpq : p = N * q := by
    unfold p q Comparison.P Comparison.Q
    nth_rw 1 [show K = K - 1 + 1 by omega]
    rw [pow_succ, mul_comm]
  have hqp : q ≤ p := hpq.symm ▸ le_mul_of_one_le_left hq'.le hN
  have hE : envelope g η K p q ≤ (N:ℝ) / q := by
    rw [envelope, ← mul_div_assoc, ← mul_assoc]
    exact div_le_div_of_nonneg_right he hq'.le
  obtain ⟨hd,hv⟩ := powers hK hN
  refine ⟨⟨hq', hqp, hN.trans (hq.trans hqp), hl, hc, hr.trans hq⟩,
    hE.trans ((div_le_one hq').mpr hq), hE.trans hd, ?_⟩
  have hratio : p / q = N := by rw [hpq, mul_div_cancel_right₀ _ hq'.ne']
  change 18 / (1 - g) * (p / q) * √(envelope g η K p q) ≤ _
  rw [hratio]
  exact (mul_le_mul (mul_le_mul_of_nonneg_right hC hn'.le)
    (sqrt_le_sqrt hE) (sqrt_nonneg _) (by positivity)).trans hv

section Gaussian

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal

/-- The quadratic exponential tilt changes the Gaussian variance to v. -/
private theorem gaussian_tilt {v : ℝ} (hv : 0 < v) :
    (∫ x, exp ((1 - v⁻¹) / 2 * x ^ 2) ∂gaussianReal 0 1) = √v := by
  let w : ℝ≥0 := ⟨v,hv.le⟩
  have hw : w ≠ 0 := by
    intro h
    exact hv.ne' (congrArg (fun z : ℝ≥0 => (z:ℝ)) h)
  have he (x : ℝ) : gaussianPDFReal 0 1 x • exp ((1 - v⁻¹) / 2 * x ^ 2) =
      √v * gaussianPDFReal 0 w x := by
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, smul_eq_mul, show (w : ℝ) = v from rfl,
      sqrt_mul (by positivity : 0 ≤ 2 * π), mul_inv_rev]
    rw [mul_assoc, ← exp_add, show -(x ^ 2) / 2 + (1 - v⁻¹) / 2 * x ^ 2 =
        -(x ^ 2) / (2 * v) by field_simp; ring, ← mul_assoc, ← mul_assoc,
        mul_inv_cancel₀ (sqrt_pos.mpr hv).ne', one_mul]
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp_rw [he]
  rw [integral_const_mul, integral_gaussianPDFReal_eq_one _ hw, mul_one]

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

omit [BorelSpace V] in
/-- Use a quadratic statistic of the output, either its squared norm or
the square of one projection. The tilt is specified through its integral. -/
private theorem tilt_lower {μ : Measure V} [IsProbabilityMeasure μ] {v d : ℝ}
    (hv : 0 < v) (hd : 0 < d) {stat : V → ℝ} (hm : ∫ y, stat y ∂μ = d * v)
    (he : (∫ y, exp ((1 - v⁻¹) / 2 * stat y) ∂stdGaussian V) = v ^ (d / 2))
    (hk : klDiv μ (stdGaussian V) ≠ ∞) :
    d * (v - 1 - log v) ≤ 2 * (klDiv μ (stdGaussian V)).toReal := by
  let f := fun y : V => (1 - v⁻¹) / 2 * stat y
  have hi : Integrable (fun y => exp (f y)) (stdGaussian V) := by
    by_contra h
    exact (rpow_pos_of_pos hv _).ne' (he.symm.trans (integral_undef h))
  have hm' : Integrable stat μ := by
    by_contra h
    exact (mul_pos hd hv).ne' (hm.symm.trans (integral_undef h))
  have hf : Integrable f μ := hm'.const_mul _
  obtain ⟨hac,hl⟩ := klDiv_ne_top_iff.mp hk
  have ht := hac.trans (absolutelyContinuous_tilted hi)
  have := isProbabilityMeasure_tilted hi
  have hn := ENNReal.toReal_nonneg (a := klDiv μ ((stdGaussian V).tilted f))
  have hmean : ∫ y, f y ∂μ = d * (v - 1) / 2 := by
    unfold f
    rw [integral_const_mul, hm]
    field_simp
  rw [toReal_klDiv_of_measure_eq ht (by simp), integral_llr_tilted_right hac hf hi hl,
    ← toReal_klDiv_of_measure_eq hac (by simp), hmean] at hn
  change (∫ y, exp (f y) ∂stdGaussian V) = _ at he
  rw [he, log_rpow hv] at hn
  linarith only [hn]

/-- A direction of the normalized output law μ. Tilting the reference
Gaussian in that direction proves the scalar entropy bound directly, even
if the remaining directions are dependent. -/
theorem projected_of_kl {μ : Measure V} [IsProbabilityMeasure μ]
    {u : V} (hu : ‖u‖ = 1) {out budget : ℝ} (hv : 0 < out / budget)
    (hm : ∫ y, ⟪u, y⟫ ^ 2 ∂μ = out / budget)
    (hk : klDiv μ (stdGaussian V) ≠ ∞) :
    Projected out budget (2 * (klDiv μ (stdGaussian V)).toReal) := by
  have hgauss : HasLaw (fun y : V => ⟪u, y⟫) (gaussianReal 0 1) (stdGaussian V) :=
    Projection.fixed hu (X := id) ⟨measurable_id.aemeasurable, Measure.map_id⟩
  let a := (1 - (out / budget)⁻¹) / 2
  have hc : Continuous (fun x : ℝ => exp (a * x ^ 2)) := by fun_prop
  have he := (hgauss.integral_comp hc.aestronglyMeasurable).trans (gaussian_tilt hv)
  rw [sqrt_eq_rpow] at he
  refine ⟨hv, ?_⟩
  simpa only [one_mul] using tilt_lower hv one_pos (hm.trans (one_mul _).symm) he hk

open GaussianList in
private theorem radial_tilt {v : ℝ} (hv : 0 < v) :
    (∫ x, exp ((1 - v⁻¹) / 2 * ‖x‖ ^ 2) ∂stdGaussian V) =
      v ^ ((Module.finrank ℝ V : ℝ) / 2) := by
  let d := (Module.finrank ℝ V : ℝ) / 2
  have hmass : mass V v = mass V 1 * v ^ d := by
    unfold mass d
    rw [mul_one, mul_rpow (by positivity) hv.le]
  have hid (y : V) : pdf 1 y * exp ((1 - v⁻¹) / 2 * ‖y‖ ^ 2) = v ^ d * pdf v y := by
    rw [GaussianList.pdf, GaussianList.pdf, div_mul_eq_mul_div, ← exp_add, hmass,
      show -‖y‖ ^ 2 / (2 * 1) + (1 - v⁻¹) / 2 * ‖y‖ ^ 2 = -‖y‖ ^ 2 / (2 * v) by
        field_simp; ring, ← mul_div_assoc, mul_comm (mass V 1) (v ^ d),
      mul_div_mul_left _ _ (rpow_pos_of_pos hv d).ne']
  rw [← gaussian_one V, GaussianList.integral_gaussian one_pos]
  simp_rw [hid]
  rw [integral_const_mul, GaussianList.integral_pdf hv, mul_one]

/-- At the state powers the Gaussian entropy bound follows by a radial tilt
of the same budget Gaussian. The normalized second moment is n times the
variance ratio. -/
theorem radial_loss {μ : Measure V} [IsProbabilityMeasure μ] {v e : ℝ}
    {n : ℕ} (hn : 0 < n) (hd : Module.finrank ℝ V = n) (hv : 0 < v)
    (hm : (∫ y, ‖y‖ ^ 2 ∂μ) = n * v)
    (hk : klDiv μ (stdGaussian V) ≠ ∞) (he : n * e = 2 * (klDiv μ (stdGaussian V)).toReal) :
    v - 1 - log v ≤ e := by
  have hn' : 0 < (n:ℝ) := by positivity
  have ht := radial_tilt (V := V) hv
  rw [hd] at ht
  exact (mul_le_mul_iff_right₀ hn').mp ((tilt_lower hv hn' hm ht hk).trans_eq he.symm)

/-- μ and ν are laws after centering and division by the square root
of each budget variance. X and Y are the input covariance operators.
The fields record just the normalizations and second moments. -/
structure Outputs (g P Q e₁ e₂ : ℝ) (n : ℕ) (μ ν : Measure V) (X Y : V →L[ℝ] V) : Prop where
  pos₁ : X.IsPositive
  pos₂ : Y.IsPositive
  finite₁ : klDiv μ (stdGaussian V) ≠ ∞
  finite₂ : klDiv ν (stdGaussian V) ≠ ∞
  loss₁ : n * e₁ = 2 * (klDiv μ (stdGaussian V)).toReal
  loss₂ : n * e₂ = 2 * (klDiv ν (stdGaussian V)).toReal
  moment₁ : ∀ u : V, ‖u‖ = 1 →
    (∫ y, ⟪u, y⟫ ^ 2 ∂μ) = B₁ g ⟪X u, u⟫ ⟪Y u, u⟫ / B₁ g P Q
  moment₂ : ∀ u : V, ‖u‖ = 1 →
    (∫ y, ⟪u, y⟫ ^ 2 ∂ν) = B₂ g ⟪X u, u⟫ ⟪Y u, u⟫ / B₂ g P Q

variable {μ ν : Measure V} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {X Y : V →L[ℝ] V} {n K : ℕ}

theorem Outputs.projections (o : Outputs g P Q e₁ e₂ n μ ν X Y) (hg : 0 < g)
    (hP : 0 < P) (hQ : 0 < Q) : Projections g P Q (n * e₁) (n * e₂) X Y := by
  rw [o.loss₁, o.loss₂]
  refine ⟨o.pos₁.isSymmetric, o.pos₂.isSymmetric, fun u hu => ?_⟩
  have hx : 0 ≤ ⟪X u, u⟫ := o.pos₁.inner_nonneg_left u
  have hy : 0 ≤ ⟪Y u, u⟫ := o.pos₂.inner_nonneg_left u
  exact ⟨projected_of_kl hu (by unfold B₁; positivity) (o.moment₁ u hu) o.finite₁,
    projected_of_kl hu (by unfold B₂; positivity) (o.moment₂ u hu) o.finite₂⟩

/-- The combined row cap in `State` is available from the affine identity
and the two total second moments. No conditional row bound is used here. -/
theorem Outputs.sum_cap (o : Outputs g P Q e₁ e₂ n μ ν X Y) (hg : 0 < g) (hg1 : g < 1)
    (hP : 0 < P) (hQ : 0 < Q) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hn : 0 < n) (hd : Module.finrank ℝ V = n)
    (hm₁ : ∫ y, ‖y‖ ^ 2 ∂μ = n * (B₁ g p q / B₁ g P Q))
    (hm₂ : ∫ y, ‖y‖ ^ 2 ∂ν = n * (B₂ g p q / B₂ g P Q))
    (haff : S + T = Λ g P Q p q - e₁ - e₂ - Δ) (hΔ : 0 ≤ Δ) :
    S + T ≤ 2 * log (1 + p + q) + L g := by
  have hb₁ : 0 < B₁ g p q := by unfold B₁; positivity
  have hb₂ : 0 < B₂ g p q := by unfold B₂; positivity
  have hB₁ : 0 < B₁ g P Q := by unfold B₁; positivity
  have hB₂ : 0 < B₂ g P Q := by unfold B₂; positivity
  have h₁ := radial_loss hn hd (div_pos hb₁ hB₁) hm₁ o.finite₁ o.loss₁
  have h₂ := radial_loss hn hd (div_pos hb₂ hB₂) hm₂ o.finite₂ o.loss₂
  rw [log_div hb₁.ne' hB₁.ne'] at h₁
  rw [log_div hb₂.ne' hB₂.ne'] at h₂
  have hc₁ : log (B₁ g p q) ≤ log (1 + p + q) := by
    apply log_le_log hb₁
    unfold B₁
    linarith only [mul_le_mul_of_nonneg_right hg1.le hq]
  have hc₂ : log (B₂ g p q) ≤ log (1 + p + q) := by
    apply log_le_log hb₂
    unfold B₂
    linarith only [mul_le_mul_of_nonneg_right hg1.le hp]
  have hu : 4 * Comparison.ref g P Q = log (B₁ g P Q) + log (B₂ g P Q) + L g := by
    unfold Comparison.ref B₁ B₂
    ring
  rw [haff, affine_ratios hB₁ hB₂, hu]
  linarith only [h₁, h₂, hc₁, hc₂, hΔ]

/-- Apply `eventually_regime` once for all the public states. The three
losses, both output divergences and the sum of input operator norms
then obey their respective bounds, uniformly for n ≤ K. -/
theorem uniform (hg : 0 < g) (hg1 : g < 1) (hη : 0 ≤ η) (r : Regime g η K P Q)
    (s : State g η P Q p q S T D e₁ e₂ Δ) (hΔ : 0 ≤ Δ) (hn : n ≤ K)
    (o : Outputs g P Q e₁ e₂ n μ ν X Y) :
    e₁ + e₂ + Δ ≤ lossCoeff g η * log P / Q ∧
    (klDiv μ (stdGaussian V)).toReal ≤ P ^ (-(1:ℝ) / 2) ∧
    (klDiv ν (stdGaussian V)).toReal ≤ P ^ (-(1:ℝ) / 2) ∧
    ‖P⁻¹ • X - ContinuousLinearMap.id ℝ V‖ + ‖Q⁻¹ • Y - ContinuousLinearMap.id ℝ V‖ ≤
      P ^ (-(9:ℝ) / 20) := by
  have h := localization hg hg1 hη r.toLarge s
  have hc := lossCoeff_pos hg hg1 hη
  have hlog := zero_lt_one.trans_le r.logP
  have hQ := r.qpos
  have hsum : (n : ℝ) * (e₁ + e₂ + Δ) ≤ envelope g η K P Q :=
    (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg n)).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hn : (n:ℝ) ≤ K) (by positivity))
  have hd := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hΔ
  have he₁ : 0 ≤ (n:ℝ) * e₁ := by rw [o.loss₁]; positivity
  have he₂ : 0 ≤ (n:ℝ) * e₂ := by rw [o.loss₂]; positivity
  have ha : n * e₁ ≤ envelope g η K P Q := by linarith only [hsum, hd, he₂]
  have hb : n * e₂ ≤ envelope g η K P Q := by linarith only [hsum, hd, he₁]
  refine ⟨h, ?_, ?_, (covariance_bound hg hg1 r.toLarge
    (o.projections hg (hQ.trans_le r.ordered) hQ) ha hb r.small).trans r.covariance⟩
  · linarith only [o.loss₁, he₁, ha, r.divergence]
  · linarith only [o.loss₂, he₂, hb, r.divergence]

end Gaussian

end Letters.Localization
