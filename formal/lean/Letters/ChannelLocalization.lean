import Letters.OutputCovariance
import Letters.RowCaps
import Letters.ChannelInfo

/-! The two actual channel laws meet the moment and divergence hypotheses
of the localization theorem. The Gaussian normalizations use the budget
powers, even when the current state's powers exceed the budgets. -/

noncomputable section

namespace Letters.Channel

open MeasureTheory ProbabilityTheory InformationTheory OutputDivergence
open Sharp Letters.Localization Real Price
open scoped ENNReal RealInnerProductSpace

variable {n K : ℕ} {a b g P Q η : ℝ}

/-- The scaled output has directional second moment equal to the ratio
of actual and budget variances. -/
theorem normalized_direction (a : ℝ) (x y : Input n)
    (hx : (∫ w, x.X w ∂x.μ) = 0) (hy : (∫ w, y.X w ∂y.μ) = 0)
    {B : ℝ} (hB : 0 < B) (u : Space n) (hu : ‖u‖ = 1) :
    (∫ z, ⟪u, z⟫ ^ 2 ∂normalized a x y B) =
      (1 + ⟪x.covariance u, u⟫ + a ^ 2 * ⟪y.covariance u, u⟫) / B := by
  have hm : Measurable (fun w : (x.Ω × y.Ω) × Space n =>
      x.X w.1.1 + a • y.X w.1.2 + w.2) :=
    (((x.measurable_X.comp measurable_fst).comp measurable_fst).add
      (((y.measurable_X.comp measurable_snd).comp measurable_fst).const_smul a)).add
        measurable_snd
  rw [normalized, integral_map (by fun_prop) (by fun_prop)]
  simp_rw [real_inner_smul_right, mul_pow, inv_pow, sq_sqrt hB.le]
  rw [integral_const_mul, law, integral_map hm.aemeasurable (by fun_prop),
    directional_moment a x y hx hy, hu, one_pow, div_eq_inv_mul]

/-- The radial second moment is the sum over all coordinates, hence the
factor n before the variance ratio. -/
theorem normalized_radial (hn : 0 < n) (a : ℝ) (x y : Input n)
    (hx : (∫ w, x.X w ∂x.μ) = 0) (hy : (∫ w, y.X w ∂y.μ) = 0)
    {B : ℝ} (hB : 0 < B) :
    (∫ z, ‖z‖ ^ 2 ∂normalized a x y B) =
      n * ((1 + x.power + a ^ 2 * y.power) / B) := by
  rw [normalized, integral_map (by fun_prop) (by fun_prop)]
  simp_rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inv_pow, sq_sqrt hB.le]
  rw [integral_const_mul, law_moment hn a x y hx hy]
  ring

/-- Both output laws satisfy the hypotheses for the relative covariance
estimate, with the original signed gains at the two receivers. -/
theorem outputs (hn : 0 < n) (ha : a ^ 2 = g) (hb : b ^ 2 = g)
    (hP : 0 < P) (hQ : 0 < Q) (x y : Input n)
    (hx : (∫ w, x.X w ∂x.μ) = 0) (hy : (∫ w, y.X w ∂y.μ) = 0) :
    Outputs g P Q (loss a x y (B₁ g P Q)) (loss b y x (B₂ g P Q)) n
      (normalized a x y (B₁ g P Q)) (normalized b y x (B₂ g P Q))
      x.covariance y.covariance := by
  have hg : 0 ≤ g := ha ▸ sq_nonneg a
  have h₁ : 0 < B₁ g P Q := by unfold B₁; positivity
  have h₂ : 0 < B₂ g P Q := by unfold B₂; positivity
  refine ⟨x.covariance_positive, y.covariance_positive, ?_, ?_,
    loss_eq hn a x y h₁, loss_eq hn b y x h₂, ?_, ?_⟩
  · rw [normalized_kl a x y h₁]
    exact (output_identity hn a x y hx hy h₁).1
  · rw [normalized_kl b y x h₂]
    exact (output_identity hn b y x hy hx h₂).1
  · intro u hu
    rw [normalized_direction a x y hx hy h₁ u hu, ha]
    rfl
  · intro u hu
    rw [normalized_direction b y x hy hx h₂ u hu, hb]
    unfold B₂
    ring

/-- The radial tilt gives the combined cap once the private information
inequality is known. The state powers need not meet either budget. -/
theorem sum_cap (hn : 0 < n) (ha : a ^ 2 = g) (hb : b ^ 2 = g)
    (hg : 0 < g) (hg1 : g < 1) (hP : 0 < P) (hQ : 0 < Q) (x y : Input n)
    (hx : (∫ w, x.X w ∂x.μ) = 0) (hy : (∫ w, y.X w ∂y.μ) = 0)
    (hΔ : 0 ≤ gap g a b x y) :
    (rows a b x y).S + (rows a b x y).T ≤ 2 * log (1 + x.power + y.power) + L g := by
  have h₁ : 0 < B₁ g P Q := by unfold B₁; positivity
  have h₂ : 0 < B₂ g P Q := by unfold B₂; positivity
  refine (outputs hn ha hb hP hQ x y hx hy).sum_cap hg hg1 hP hQ
    x.power_nonneg y.power_nonneg hn (by simp [Space]) ?_ ?_
    (affine hn x y hx hy ha hb hP.le hQ.le) hΔ
  · rw [normalized_radial hn a x y hx hy h₁, ha]
    rfl
  · rw [normalized_radial hn b y x hy hx h₂, hb]
    unfold B₂
    ring

/-- Raw output divergences at the two receivers. The measure inequalities
are stated before normalization so that they can be used for clipping. -/
structure OutputBounds (a b P Q : ℝ) (x y : Input n) : Prop where
  first : klDiv (law a x y) (GaussianList.gaussian (Space n) (1 + P + a ^ 2 * Q)) ≤
    ENNReal.ofReal (P ^ (-1 / 2 : ℝ))
  second : klDiv (law b y x) (GaussianList.gaussian (Space n) (1 + Q + b ^ 2 * P)) ≤
    ENNReal.ofReal (P ^ (-1 / 2 : ℝ))

private theorem kl_of_real_bound {d : ℝ≥0∞} {r : ℝ} (hd : d ≠ ∞) (h : d.toReal ≤ r) :
    d ≤ ENNReal.ofReal r :=
  (ENNReal.ofReal_toReal hd).symm.trans_le (ENNReal.ofReal_le_ofReal h)

/-- Localization for a centered state, at either choice of the two signs.
The raw KL bounds and the relative covariance bounds use the same cutoff. -/
theorem localize (hn : 0 < n) (hnK : n ≤ K) (ha : a ^ 2 = g) (hb : b ^ 2 = g)
    (hg : 0 < g) (hg1 : g < 1) (hη : 0 ≤ η) (r : Regime g η K P Q) (x y : Input n)
    (hx : (∫ w, x.X w ∂x.μ) = 0) (hy : (∫ w, y.X w ∂y.μ) = 0)
    (hΔ : 0 ≤ gap g a b x y)
    (hhigh : Λ g P Q x.power y.power - 5 * C g / P ≤
      F g η Q (rows a b x y).S (rows a b x y).T (rows a b x y).D) :
    loss a x y (B₁ g P Q) + loss b y x (B₂ g P Q) + gap g a b x y ≤
      lossCoeff g η * log P / Q ∧
    OutputBounds a b P Q x y ∧
    ‖P⁻¹ • x.covariance - ContinuousLinearMap.id ℝ (Space n)‖ +
      ‖Q⁻¹ • y.covariance - ContinuousLinearMap.id ℝ (Space n)‖ ≤ P ^ (-(9:ℝ) / 20) := by
  have hQ := r.qpos
  have hP := hQ.trans_le r.ordered
  have h₁ : 0 < B₁ g P Q := by unfold B₁; positivity
  have h₂ : 0 < B₂ g P Q := by unfold B₂; positivity
  have o := outputs hn ha hb hP hQ x y hx hy
  have ha' : |a| ≤ 1 := by nlinarith [sq_abs a]
  have hb' : |b| ≤ 1 := by nlinarith [sq_abs b]
  have hS : 0 ≤ (rows a b x y).S :=
    add_nonneg (row_nonneg a x y false false) (row_nonneg b y x true true)
  have hT : 0 ≤ (rows a b x y).T :=
    add_nonneg (row_nonneg b y x false false) (row_nonneg a x y true true)
  have s : State g η P Q x.power y.power (rows a b x y).S (rows a b x y).T
      (rows a b x y).D (loss a x y (B₁ g P Q)) (loss b y x (B₂ g P Q)) (gap g a b x y) :=
    ⟨x.power_nonneg, y.power_nonneg, hS, hT, capS ha' hb' x y hn, capD ha' hb' x y hn,
      sum_cap hn ha hb hg hg1 hP hQ x y hx hy hΔ, affine hn x y hx hy ha hb hP.le hQ.le, hhigh⟩
  obtain ⟨hs, hd, he, hv⟩ := Letters.Localization.uniform hg hg1 hη r s hΔ hnK o
  refine ⟨hs, ⟨?_, ?_⟩, hv⟩
  · have h := kl_of_real_bound o.finite₁ hd
    rw [normalized_kl a x y h₁] at h
    rw [ha]
    exact h
  · have h := kl_of_real_bound o.finite₂ he
    rw [normalized_kl b y x h₂] at h
    rw [hb, show 1 + Q + g * P = B₂ g P Q by unfold B₂; ring]
    exact h

end Letters.Channel
