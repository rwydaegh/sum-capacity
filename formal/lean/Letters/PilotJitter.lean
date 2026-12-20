import Letters.Pilot
import Letters.BoostEntropy

/-! Add two independent standard Gaussian vectors to the two parts of
a signal. The extended label reveals the first vector. -/
noncomputable section

namespace Letters.Pilot.Parts

open MeasureTheory ProbabilityTheory Channel Real
open scoped RealInnerProductSpace

variable {n : ℕ} (x : Parts n) {t : ℝ}

local notation "γ" => stdGaussian (Space n)

private theorem jitter_energy {X : x.Ω → Space n} (hX : Measurable X)
    (hi : Integrable (fun z => ‖X z‖ ^ 2) x.μ)
    {A : Space n × Space n → Space n} (hA : MeasurePreserving A (Measure.prod γ γ) γ) (t : ℝ) :
    Integrable (fun z => ‖X z.1 + √t • A z.2‖ ^ 2) (x.μ.prod (Measure.prod γ γ)) ∧
    (∫ z, ‖X z.1 + √t • A z.2‖ ^ 2 ∂x.μ.prod (Measure.prod γ γ)) =
      (∫ z, ‖X z‖ ^ 2 ∂x.μ) + (√t)^2 * n := by
  let f : Space n × Space n → Space n := fun y => √t • A y
  have hf : Measurable f := hA.measurable.const_smul (√t)
  have he : (Measure.prod γ γ).map f = Measure.map (fun y => √((√t)^2) • y) γ := by
    have h : Measurable (fun z : Space n => √t • z) := measurable_id.const_smul (√t)
    conv_rhs => rw [sqrt_sq (sqrt_nonneg t), ← hA.map_eq, Measure.map_map h hA.measurable]
    rfl
  exact Smoothed.boost_energy (X := X) (T := f) (μ := x.μ) (ν := Measure.prod γ γ)
    hX hi hf (sq_nonneg (√t)) he

private theorem jitter_cross (t : ℝ) (u v : Space n) :
    (∫ z, ⟪u + √t • z.1, v + √t • z.2⟫ ∂Measure.prod γ γ) = ⟪u,v⟫ := by
  have hi : Integrable (fun z : Space n => z) γ := IsGaussian.integrable_id
  have hg : Integrable (fun z : Space n => √t • z) γ := hi.smul (√t)
  have he (w : Space n) : (∫ z, w + √t • z ∂γ) = w := by
    rw [integral_add (integrable_const w) hg, integral_const, probReal_univ, one_smul,
      integral_smul, integral_id_stdGaussian, smul_zero, add_zero]
  have h := integral_prod_bilin (innerSL ℝ)
    ((integrable_const (μ := γ) u).fun_add hg) ((integrable_const (μ := γ) v).fun_add hg)
  exact h.trans (by rw [he, he]; rfl)

private theorem jitter_orthogonal (t : ℝ) :
    (∫ z, ⟪x.M z.1 + √t • z.2.1, x.V z.1 + √t • z.2.2⟫ ∂x.μ.prod (Measure.prod γ γ)) = 0 := by
  have hm := (memLp_two_iff_integrable_sq_norm
    ((x.mM.comp measurable_fst).add (measurable_snd.fst.const_smul (√t))).aestronglyMeasurable).mpr
      (x.jitter_energy x.mM x.iM measurePreserving_fst t).1
  have hv := (memLp_two_iff_integrable_sq_norm
    ((x.mV.comp measurable_fst).add (measurable_snd.snd.const_smul (√t))).aestronglyMeasurable).mpr
      (x.jitter_energy x.mV x.iV measurePreserving_snd t).1
  have hi : Integrable (fun z =>
      ⟪x.M z.1 + √t • z.2.1, x.V z.1 + √t • z.2.2⟫) (x.μ.prod (Measure.prod γ γ)) :=
    (hm.norm.integrable_mul hv.norm).mono'
      (hm.aestronglyMeasurable.inner hv.aestronglyMeasurable)
      (ae_of_all _ fun _ => norm_inner_le_norm _ _)
  rw [integral_prod _ hi]
  simp_rw [jitter_cross]
  exact x.orthogonal

/-- Smooth both signal parts and include the first fresh Gaussian vector
in the label. Thus the enlarged predictor is a function of the new label. -/
def smoothParts (t : ℝ) : Parts n where
  Ω := x.Ω × Space n × Space n
  μ := x.μ.prod (Measure.prod γ γ)
  W := x.W × Space n
  D z := (x.D z.1, z.2.1)
  predict w := x.predict w.1 + √t • w.2
  V z := x.V z.1 + √t • z.2.2
  mD := (x.mD.comp measurable_fst).prodMk measurable_snd.fst
  mp := (x.mp.comp measurable_fst).add (measurable_snd.const_smul (√t))
  mV := (x.mV.comp measurable_fst).add (measurable_snd.snd.const_smul (√t))
  iM := (x.jitter_energy x.mM x.iM measurePreserving_fst t).1
  iV := (x.jitter_energy x.mV x.iV measurePreserving_snd t).1
  orthogonal := x.jitter_orthogonal t

theorem smoothParts_p (hn : 0 < n) (ht : 0 ≤ t) :
    (x.smoothParts t).p = x.p + t := by
  have h := (x.jitter_energy x.mM x.iM measurePreserving_fst t).2
  rw [sq_sqrt ht] at h
  exact (congrArg (· / (n:ℝ)) h).trans (by
    rw [add_div, mul_div_cancel_right₀ _ (by positivity)]
    rfl)

theorem smoothParts_q (hn : 0 < n) (ht : 0 ≤ t) :
    (x.smoothParts t).q = x.q + t := by
  have h := (x.jitter_energy x.mV x.iV measurePreserving_snd t).2
  rw [sq_sqrt ht] at h
  exact (congrArg (· / (n:ℝ)) h).trans (by
    rw [add_div, mul_div_cancel_right₀ _ (by positivity)]
    rfl)

end Letters.Pilot.Parts
