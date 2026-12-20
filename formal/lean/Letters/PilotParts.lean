import Letters.Pilot
import Letters.MarkFisher
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-! Split a normalized codeword into its conditional mean given the
pilot observation and a scaled prediction error. Both the predictor and
the observation are defined at every point of the sampling space. -/

noncomputable section

namespace Letters.Pilot

open MeasureTheory ProbabilityTheory Channel Operational Real
open scoped RealInnerProductSpace MeasureTheory

variable {n : ℕ}

section Projection

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {D Z : Ω → Space n}

private def fitted (μ : Measure Ω) [IsProbabilityMeasure μ] (D Z : Ω → Space n) (ω : Ω) :=
  ScoreTest.mean μ D Z (D ω)

private theorem fitted_lp (hD : Measurable D) (hZ : MemLp Z 2 μ) :
    MemLp (fitted μ D Z) 2 μ :=
  (hZ.condExp (m := MeasurableSpace.comap D inferInstance) (by norm_num)).ae_eq
    (condExp_ae_eq_integral_condDistrib' hD (hZ.integrable (by norm_num)))

omit [IsProbabilityMeasure μ] in
private theorem inner_integrable {X Y : Ω → Space n} (hx : MemLp X 2 μ) (hy : MemLp Y 2 μ) :
    Integrable (fun ω => ⟪X ω, Y ω⟫) μ :=
  (hx.norm.integrable_mul hy.norm).mono'
    (hx.aestronglyMeasurable.inner hy.aestronglyMeasurable)
    (ae_of_all _ fun _ => norm_inner_le_norm _ _)

private theorem error_orthogonal (hD : Measurable D) (hZ : MemLp Z 2 μ)
    {k : Space n → Space n} (hk : Measurable k) (hi : MemLp (fun ω => k (D ω)) 2 μ) :
    (∫ ω, ⟪k (D ω), Z ω - fitted μ D Z ω⟫ ∂μ) = 0 := by
  have hm : StronglyMeasurable[MeasurableSpace.comap D inferInstance] (fun ω => k (D ω)) :=
    (hk.comp (Measurable.of_comap_le le_rfl)).stronglyMeasurable
  have he := condExp_bilin_of_stronglyMeasurable_left (innerSL ℝ) hm
    (inner_integrable hi hZ) (hZ.integrable (by norm_num))
  have hc : μ[Z | MeasurableSpace.comap D inferInstance] =ᵐ[μ] fitted μ D Z :=
    condExp_ae_eq_integral_condDistrib' hD (hZ.integrable (by norm_num))
  simp_rw [inner_sub_right]
  rw [integral_sub (inner_integrable hi hZ) (inner_integrable hi (fitted_lp hD hZ)),
    sub_eq_zero, ← integral_condExp hD.comap_le (f := fun ω => ⟪k (D ω), Z ω⟫)]
  apply integral_congr_ae
  filter_upwards [he, hc] with ω hω hω'
  rw [← hω']
  exact hω

end Projection

variable (u : User n) {P t : ℝ}

/-- The uniform message and independent standard Gaussian pilot noise. -/
def pilotLaw := (Fano.uniform u.M).prod (stdGaussian (Space n))

instance pilotLaw_probability : IsProbabilityMeasure (pilotLaw u) := by
  unfold pilotLaw
  infer_instance

def reading (b t : ℝ) (w : u.M × Space n) := √t • (b • u.X w.1) + w.2

def word (P : ℝ) (w : u.M × Space n) := (√P)⁻¹ • u.X w.1

theorem measurable_reading (b t : ℝ) : Measurable (reading u b t) :=
  ((((measurable_of_finite u.X).comp measurable_fst).const_smul b).const_smul (√t)).add
    measurable_snd

theorem measurable_word (P : ℝ) : Measurable (word u P) :=
  ((measurable_of_finite u.X).comp measurable_fst).const_smul (√P)⁻¹

theorem word_lp (P : ℝ) : MemLp (word u P) 2 (pilotLaw u) := by
  have hx : MemLp u.X 2 (Fano.uniform u.M) :=
    (memLp_two_iff_integrable_sq_norm (measurable_of_finite u.X).aestronglyMeasurable).mpr
      Integrable.of_finite
  exact (hx.comp_fst (stdGaussian (Space n))).const_smul (√P)⁻¹

/-- The pilot is a noisy copy of the exact interfering word. This formula
continues to make sense at zero power. -/
def parts (P b t : ℝ) : Parts n :=
  let D := reading u b t
  let Z := word u P
  let μ := pilotLaw u
  let k := ScoreTest.mean μ D Z
  let a := (τ (b * √P))⁻¹
  have hD := measurable_reading u b t
  have hZ := word_lp u P
  have hk : Measurable k := ScoreTest.measurable_mean
  have hi := fitted_lp hD hZ
  { Ω := u.M × Space n
    μ := μ
    W := Space n
    D := D
    predict := k
    V := fun w => a • (Z w - k (D w))
    mD := hD
    mp := hk
    mV := ((measurable_word u P).sub (hk.comp hD)).const_smul a
    iM := hi.norm.integrable_sq
    iV := ((hZ.sub hi).const_smul a).norm.integrable_sq
    orthogonal := by
      simp_rw [real_inner_smul_right]
      rw [integral_const_mul, show (∫ w, ⟪k (D w), Z w - k (D w)⟫ ∂μ) = 0 from
        error_orthogonal hD hZ hk hi, mul_zero] }

theorem parts_normalized (P b t : ℝ) (w : u.M × Space n) :
    (parts u P b t).M w + τ (b * √P) • (parts u P b t).V w = word u P w := by
  have hp : 0 < τ (b * √P) := by unfold τ; positivity
  change (parts u P b t).M w +
    τ (b * √P) • ((τ (b * √P))⁻¹ • (word u P w - (parts u P b t).M w)) = _
  rw [smul_inv_smul₀ hp.ne', add_sub_cancel]

theorem word_recover (hP : 0 ≤ P) (hu : u.energy P) (w : u.M × Space n) :
    √P • word u P w = u.X w.1 := by
  rcases hP.eq_or_lt with h | h
  · have hx := hu w.1
    rw [← h, mul_zero] at hx
    have hz : u.X w.1 = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg (u.X w.1)])
    simp [word, hz]
  · exact smul_inv_smul₀ (sqrt_pos.mpr h).ne' _

theorem parts_recover (hP : 0 ≤ P) (hu : u.energy P) (b t : ℝ) (w : u.M × Space n) :
    √P • ((parts u P b t).M w + τ (b * √P) • (parts u P b t).V w) = u.X w.1 := by
  rw [parts_normalized, word_recover u hP hu]

/-- The prediction used by the constructed parts is a version of the
conditional expectation on the actual product probability space. -/
theorem parts_condExp (P b t : ℝ) :
    (fun w : u.M × Space n => (parts u P b t).M w) =ᵐ[pilotLaw u]
      (pilotLaw u)[word u P | MeasurableSpace.comap (reading u b t) inferInstance] :=
  (condExp_ae_eq_integral_condDistrib' (measurable_reading u b t)
    ((word_lp u P).integrable (by norm_num))).symm

theorem parts_error_orthogonal (P b t : ℝ) {k : Space n → Space n} (hk : Measurable k)
    (hi : MemLp (fun w => k (reading u b t w)) 2 (pilotLaw u)) :
    (∫ w, ⟪k (reading u b t w), (parts u P b t).V w⟫ ∂pilotLaw u) = 0 := by
  change (∫ w, ⟪k (reading u b t w), (τ (b * √P))⁻¹ • (word u P w -
    fitted (pilotLaw u) (reading u b t) (word u P) w)⟫ ∂pilotLaw u) = 0
  simp_rw [real_inner_smul_right]
  rw [integral_const_mul, error_orthogonal (measurable_reading u b t) (word_lp u P) hk hi,
    mul_zero]

theorem split_energy {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {X Y : Ω → Space n} (hx : MemLp X 2 μ) (hy : MemLp Y 2 μ)
    (ho : (∫ z, ⟪X z, Y z⟫ ∂μ) = 0) (a : ℝ) :
    (∫ z, ‖X z + a • Y z‖ ^ 2 ∂μ) =
      (∫ z, ‖X z‖ ^ 2 ∂μ) + a ^ 2 * ∫ z, ‖Y z‖ ^ 2 ∂μ := by
  have he (x y : Space n) : ‖x + a • y‖ ^ 2 =
      ‖x‖ ^ 2 + (2 * a) * ⟪x, y⟫ + a ^ 2 * ‖y‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      real_inner_smul_right, mul_assoc]
  have hi := hx.norm.integrable_sq
  have hj := (inner_integrable hx hy).const_mul (2 * a)
  have hk := hy.norm.integrable_sq.const_mul (a ^ 2)
  simp_rw [he]
  rw [integral_add (hi.fun_add hj) hk, integral_add hi hj, integral_const_mul,
    integral_const_mul, ho, mul_zero, add_zero]

theorem word_energy (hP : 0 ≤ P) (hu : u.energy P) :
    (∫ w, ‖word u P w‖ ^ 2 ∂pilotLaw u) ≤ n := by
  have he (w : u.M × Space n) : ‖word u P w‖ ^ 2 ≤ n := by
    rcases hP.eq_or_lt with h | h
    · simp [← h, word]
    · have hX := hu w.1
      rw [← word_recover u hP hu w, norm_smul, Real.norm_eq_abs, mul_pow,
        sq_abs, sq_sqrt hP, mul_comm (n : ℝ)] at hX
      exact (mul_le_mul_iff_right₀ h).mp hX
  exact (integral_mono (word_lp u P).norm.integrable_sq (integrable_const _) he).trans_eq
    (by rw [integral_const, probReal_univ, one_smul])

/-- Orthogonality gives an exact decomposition of the normalized signal power. -/
theorem parts_power_eq (P b t : ℝ) :
    (parts u P b t).p + τ (b * √P) ^ 2 * (parts u P b t).q =
      (∫ w, ‖word u P w‖ ^ 2 ∂pilotLaw u) / n := by
  let x := parts u P b t
  have hM : MemLp x.M 2 x.μ :=
    (memLp_two_iff_integrable_sq_norm x.mM.aestronglyMeasurable).mpr x.iM
  have hV : MemLp x.V 2 x.μ :=
    (memLp_two_iff_integrable_sq_norm x.mV.aestronglyMeasurable).mpr x.iV
  have h := split_energy hM hV x.orthogonal (τ (b * √P))
  have he (w : x.Ω) : x.M w + τ (b * √P) • x.V w = word u P w :=
    parts_normalized u P b t w
  simp_rw [he] at h
  change x.p + τ (b * √P) ^ 2 * x.q = (∫ w, ‖word u P w‖ ^ 2 ∂x.μ) / n
  rw [Parts.p, Parts.q, ← mul_div_assoc, ← add_div, h]

theorem parts_power (hP : 0 ≤ P) (hu : u.energy P) (b t : ℝ) (hn : 0 < n) :
    (parts u P b t).p + τ (b * √P) ^ 2 * (parts u P b t).q ≤ 1 := by
  rw [parts_power_eq, div_le_one (by positivity)]
  exact word_energy u hP hu

theorem reading_lp (b t : ℝ) : MemLp (reading u b t) 2 (pilotLaw u) := by
  have hx : MemLp u.X 2 (Fano.uniform u.M) :=
    (memLp_two_iff_integrable_sq_norm (measurable_of_finite u.X).aestronglyMeasurable).mpr
      Integrable.of_finite
  have hz : MemLp (fun w => w.2) 2 (pilotLaw u) :=
    (IsGaussian.memLp_two_id (μ := stdGaussian (Space n))).comp_snd (Fano.uniform u.M)
  exact (((hx.comp_fst (stdGaussian (Space n))).const_smul b).const_smul (√t)).add hz

private theorem reading_noise (ht : 0 < t) :
    (∫ w, ‖(-(√t)⁻¹) • w.2‖ ^ 2 ∂pilotLaw u) = (n : ℝ) / t := by
  rw [pilotLaw, integral_fun_snd (fun z => ‖(-(√t)⁻¹) • z‖ ^ 2), probReal_univ, one_smul]
  simp_rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, neg_sq, inv_pow, sq_sqrt ht.le]
  rw [integral_const_mul, MarkFisher.second, finrank_euclideanSpace_fin, div_eq_inv_mul]

/-- Compare the projected estimator of the interfering word with the
direct estimator D/√t. The latter has noise power 1/t. -/
theorem parts_pilot_error (hP : 0 ≤ P) (hu : u.energy P) (b : ℝ) (ht : 0 < t) (hn : 0 < n) :
    (b * √P * τ (b * √P)) ^ 2 * (parts u P b t).q ≤ 1 / t := by
  let x := parts u P b t
  let l := b * √P
  let k := fun d : Space n => l • x.predict d - (√t)⁻¹ • d
  have hk : Measurable k := (x.mp.const_smul l).sub (measurable_id.const_smul (√t)⁻¹)
  have hM : MemLp (fun w : u.M × Space n => x.M w) 2 (pilotLaw u) :=
    (memLp_two_iff_integrable_sq_norm x.mM.aestronglyMeasurable).mpr x.iM
  have hV : MemLp (fun w : u.M × Space n => x.V w) 2 (pilotLaw u) :=
    (memLp_two_iff_integrable_sq_norm x.mV.aestronglyMeasurable).mpr x.iV
  have hi : MemLp (fun w => k (reading u b t w)) 2 (pilotLaw u) :=
    (hM.const_smul l).sub ((reading_lp u b t).const_smul (√t)⁻¹)
  have h := split_energy hi hV (parts_error_orthogonal u P b t hk hi) (l * τ l)
  have he (w : u.M × Space n) :
      k (reading u b t w) + (l * τ l) • x.V w = (-(√t)⁻¹) • w.2 := by
    have hr : l • (x.M w + τ l • x.V w) = b • u.X w.1 :=
      (mul_smul b (√P) _).trans (congrArg (b • ·) (parts_recover u hP hu b t w))
    change l • x.M w - (√t)⁻¹ • reading u b t w + (l * τ l) • x.V w = _
    rw [sub_add_eq_add_sub, mul_smul l, ← smul_add, hr, reading, smul_add,
      inv_smul_smul₀ (sqrt_pos.mpr ht).ne', neg_smul]
    abel
  simp_rw [he] at h
  rw [reading_noise u ht] at h
  have hb : (l * τ l) ^ 2 * (∫ w, ‖x.V w‖ ^ 2 ∂pilotLaw u) ≤ (n : ℝ) / t :=
    h.symm ▸ le_add_of_nonneg_left (integral_nonneg (fun _ => sq_nonneg _))
  change (l * τ l) ^ 2 * ((∫ w, ‖x.V w‖ ^ 2 ∂pilotLaw u) / n) ≤ _
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
  exact hb.trans_eq (by ring)

/-- The residual has bounded power even for arbitrarily large cross
gains. The bounds also cover zero gain and zero power. -/
theorem parts_bounded (hP : 0 ≤ P) (hu : u.energy P) (b : ℝ) (ht : 0 < t) (hn : 0 < n) :
    (parts u P b t).bounded t := by
  let x := parts u P b t
  let l := b * √P
  have hp : 0 ≤ x.p := div_nonneg (integral_nonneg (fun _ => sq_nonneg _)) (Nat.cast_nonneg _)
  have hq : 0 ≤ x.q := div_nonneg (integral_nonneg (fun _ => sq_nonneg _)) (Nat.cast_nonneg _)
  have h := parts_power u hP hu b t hn
  have he : τ l ^ 2 + (l * τ l) ^ 2 = 1 := by
    rw [mul_pow, ← one_add_mul, τ, inv_pow, sq_sqrt (by positivity), mul_inv_cancel₀ (by positivity)]
  refine ⟨(le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) hq)).trans h, ?_⟩
  have hr : τ l ^ 2 * x.q ≤ 1 := (le_add_of_nonneg_left hp).trans h
  calc
    x.q = (τ l ^ 2 + (l * τ l) ^ 2) * x.q := by rw [he, one_mul]
    _ ≤ _ := by rw [add_mul]; exact add_le_add hr (parts_pilot_error u hP hu b ht hn)

end Letters.Pilot
