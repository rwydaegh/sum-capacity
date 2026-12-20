import Six.HeatFlow

/-! The relative Fisher trace as a squared norm at an actual noisy
observation. We give the score regression identity in test-function
form, so it remains valid at zero-mass indices after summing. -/

noncomputable section

namespace Six.Heat
open Letters Letters.ShiftLaw
open MeasureTheory ProbabilityTheory Entropy Finset Real
open scoped RealInnerProductSpace

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem pair_int {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → E} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun x => ⟪f x, g x⟫) μ :=
  (hf.norm.integrable_mul hg.norm).mono'
    (hf.aestronglyMeasurable.inner hg.aestronglyMeasurable)
    (ae_of_all _ fun _ => norm_inner_le_norm _ _)

variable (q : Law ι) (z : ι → E)

private theorem atom_add (i : ι) (x : E) :
    atom q z i (z i + x) = q.prob i * GaussianList.pdf 1 x := by
  rw [GaussianBlock.atom_eq, add_sub_cancel_left]

open InformationDerivative

private theorem bound_score (y : E) : ‖score q z y‖ ≤ ‖y‖ + ‖z‖ := by
  rw [score_eq]
  refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
  unfold mean
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ j, post q z y j * ‖z‖ := by
      refine sum_le_sum fun j _ => ?_
      rw [norm_smul, Real.norm_of_nonneg (post_nonneg _ _ _ _)]
      exact mul_le_mul_of_nonneg_left (norm_le_pi_norm z j) (post_nonneg _ _ _ _)
    _ = _ := by rw [← sum_mul, post_sum, one_mul]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local notation "γ" => stdGaussian E

theorem score_lp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : Ω → E} (hf : MemLp f 2 μ) :
    MemLp (fun x => score q z (f x)) 2 μ := by
  refine (hf.norm.add (memLp_const ‖z‖)).mono'
    ((measurable_score q z).comp_aemeasurable hf.aestronglyMeasurable.aemeasurable).aestronglyMeasurable ?_
  exact ae_of_all _ fun _ => bound_score q z _

theorem S_lp (i : ι) : MemLp (fun x => score q z (z i + x)) 2 γ :=
  score_lp q z ((memLp_const (z i)).add IsGaussian.memLp_two_id)

/-- Integrate a test against one weighted component, before summation. -/
private theorem test_atom (i : ι) (g : E → ℝ)
    (hg : Integrable (fun x => g (z i + x)) γ) :
    Integrable (fun y => atom q z i y * g y) ∧
      q.prob i * (∫ x, g (z i + x) ∂γ) = ∫ y, atom q z i y * g y := by
  rw [← GaussianList.gaussian_one, GaussianList.gaussian, Empirical.output] at hg ⊢
  have hm := (GaussianList.continuous_pdf (E := E) 1).measurable.ennreal_ofReal
  have hn : ∀ᵐ x : E ∂volume, ENNReal.ofReal (GaussianList.pdf 1 x) < ⊤ :=
    ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  rw [integrable_withDensity_iff_integrable_smul' hm hn] at hg
  rw [integral_withDensity_eq_integral_toReal_smul hm hn]
  simp only [ENNReal.toReal_ofReal (GaussianList.pdf_pos one_pos _).le, smul_eq_mul] at hg ⊢
  constructor
  · have h := (hg.const_mul (q.prob i)).comp_sub_right (z i)
    refine h.congr (ae_of_all _ fun y => ?_)
    dsimp only
    have he := atom_add q z i (y - z i)
    rw [add_sub_cancel] at he ⊢
    rw [he, mul_assoc]
  · rw [← integral_const_mul,
      ← integral_add_left_eq_self (fun y => atom q z i y * g y) (z i)]
    simp only [atom_add, mul_assoc]

private theorem test_sum (g : ι → E → ℝ)
    (hg : ∀ i, Integrable (fun x => g i (z i + x)) γ) :
    (∑ i, q.prob i * ∫ x, g i (z i + x) ∂γ) = ∫ y, ∑ i, atom q z i y * g i y := by
  rw [integral_finsetSum _ (fun i _ => (test_atom q z i (g i) (hg i)).1)]
  exact sum_congr rfl fun i _ => (test_atom q z i (g i) (hg i)).2

theorem score_energy :
    (∑ i, q.prob i * ∫ x, ‖score q z (z i + x)‖ ^ 2 ∂γ) = fisher q z := by
  refine (test_sum q z (fun _ y => ‖score q z y‖ ^ 2)
    (fun i => (S_lp q z i).norm.integrable_sq)).trans ?_
  simp_rw [← sum_mul]
  rfl

/-- The mixture score and the noise have the same pairing with any
square-integrable function of the noisy sample. -/
theorem test_score (g : E → E) (hg : ∀ i, MemLp (fun x => g (z i + x)) 2 γ) :
    (∑ i, q.prob i * ∫ x, ⟪score q z (z i + x), g (z i + x)⟫ ∂γ) =
      ∑ i, q.prob i * ∫ x, ⟪x, g (z i + x)⟫ ∂γ := by
  have hn (i : ι) : Integrable (fun x => ⟪z i + x - z i, g (z i + x)⟫) γ := by
    simp only [add_sub_cancel_left]
    exact pair_int IsGaussian.memLp_two_id (hg i)
  have he := test_sum q z (fun i y => ⟪y - z i, g y⟫) hn
  simp only [add_sub_cancel_left] at he
  refine (test_sum q z (fun _ y => ⟪score q z y, g y⟫)
    (fun i => pair_int (S_lp q z i) (hg i))).trans (Eq.trans ?_ he.symm)
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only
  rw [← sum_mul]
  change pdf q z y * ⟪∑ i, post q z y i • ((1 : ℝ)⁻¹ • (y - z i)), g y⟫ = _
  simp only [inv_one, one_smul, sum_inner, real_inner_smul_left, mul_sum, ← mul_assoc, pdf_post]

theorem score_mean : (∑ i, q.prob i • ∫ x, score q z (z i + x) ∂γ) = 0 := by
  let m := ∑ i, q.prob i • ∫ x, score q z (z i + x) ∂γ
  have he (v : E) : ⟪v, m⟫ = 0 := by
    have h := test_score q z (fun _ => v) (fun _ => memLp_const _)
    have hi (i : ι) : Integrable (fun x => score q z (z i + x)) γ :=
      (S_lp q z i).integrable (by simp)
    have hn : Integrable (fun x : E => x) γ := IsGaussian.integrable_id
    simp only [real_inner_comm v _, integral_inner hn, integral_id_stdGaussian,
      inner_zero_right, mul_zero, sum_const_zero, integral_inner (hi _)] at h
    simpa only [m, inner_sum, real_inner_smul_right] using h
  exact inner_self_eq_zero.mp (he m)

/-- The mixed moment of the score and its observation equals the dimension. -/
theorem score_observation :
    (∑ i, q.prob i * ∫ x, ⟪score q z (z i + x), z i + x⟫ ∂γ) =
      (Module.finrank ℝ E : ℝ) := by
  have hn : MemLp (fun x : E => x) 2 γ := IsGaussian.memLp_two_id
  have he (v : E) : (∫ x, ⟪x, v + x⟫ ∂γ) = (Module.finrank ℝ E : ℝ) := by
    simp only [inner_add_right, real_inner_self_eq_norm_sq, real_inner_comm v _]
    have hi : Integrable (fun x : E => x) γ := IsGaussian.integrable_id
    rw [integral_add (pair_int (memLp_const v) hn) hn.norm.integrable_sq,
      integral_inner hi, integral_id_stdGaussian, inner_zero_right, zero_add, MarkFisher.second]
  rw [test_score q z (fun y => y) (fun i => (memLp_const (z i)).add hn)]
  simp_rw [he, ← sum_mul, q.total, one_mul]

theorem observation_energy :
    (∑ i, q.prob i * ∫ x, ‖z i + x‖ ^ 2 ∂γ) =
      (Module.finrank ℝ E : ℝ) + ∑ i, q.prob i * ‖z i‖ ^ 2 := by
  refine (test_sum q z (fun _ y => ‖y‖ ^ 2)
    (fun i => ((memLp_const (z i)).add (IsGaussian.memLp_two_id (μ := γ))).norm.integrable_sq)).trans ?_
  simp_rw [← sum_mul]
  exact (mixture_moment q z).2

theorem score_difference_energy (a b : ℝ) :
    (∑ i, q.prob i * ∫ x, ‖a • score q z (z i + x) - b • (z i + x)‖ ^ 2 ∂γ) =
      a ^ 2 * fisher q z - 2 * a * b * Module.finrank ℝ E +
        b ^ 2 * ((Module.finrank ℝ E : ℝ) + ∑ i, q.prob i * ‖z i‖ ^ 2) := by
  have he (v w : E) : ‖a • v - b • w‖ ^ 2 =
      a ^ 2 * ‖v‖ ^ 2 - 2 * a * b * ⟪v, w⟫ + b ^ 2 * ‖w‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      mul_pow, mul_pow, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right]
    ring
  rw [← score_energy q z, ← observation_energy q z, ← score_observation q z,
    mul_sum, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  have hs := S_lp q z i
  have hu : MemLp (fun x => z i + x) 2 γ := (memLp_const (z i)).add IsGaussian.memLp_two_id
  have h₁ := hs.norm.integrable_sq.const_mul (a ^ 2)
  have h₂ := (pair_int hs hu).const_mul (2 * a * b)
  have h₃ := hu.norm.integrable_sq.const_mul (b ^ 2)
  simp_rw [he]
  have h₁₂ : Integrable (fun x => a ^ 2 * ‖score q z (z i + x)‖ ^ 2 -
      2 * a * b * ⟪score q z (z i + x), z i + x⟫) γ := h₁.sub h₂
  rw [integral_add h₁₂ h₃, integral_sub h₁ h₂, integral_const_mul,
    integral_const_mul, integral_const_mul]
  ring

/-- Evaluate the relative score at the observed sample in the original
units. The square includes the factor B from score projection. -/
theorem J_integral {t B : ℝ} (ht : 0 < t) (hB : 0 < B) :
    (∑ i, q.prob i * ∫ x,
      ‖B • ((√t)⁻¹ • score q (units (√t) z) ((√t)⁻¹ • z i + x)) - (z i + √t • x)‖ ^ 2 ∂γ) =
      B ^ 2 * J q z t B := by
  have hs := sqrt_pos.mpr ht
  have he (i : ι) (x : E) : z i + √t • x = √t • (units (√t) z i + x) := by
    simp only [units, smul_add, smul_inv_smul₀ hs.ne']
  have hu : (∑ i, q.prob i * ‖units (√t) z i‖ ^ 2) =
      (∑ i, q.prob i * ‖z i‖ ^ 2) / t := by
    rw [Finset.sum_div]
    refine sum_congr rfl fun i _ => ?_
    simp only [units, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      inv_pow, sq_sqrt ht.le]
    ring
  simp_rw [he, smul_smul]
  refine (score_difference_energy q (units (√t) z) (B * (√t)⁻¹) (√t)).trans ?_
  rw [hu, J, scaledFisher_eq hs, mul_pow, inv_pow, sq_sqrt ht.le, moment]
  field_simp
  ring

theorem J_nonneg {t B : ℝ} (ht : 0 < t) (hB : 0 < B) : 0 ≤ J q z t B := by
  apply nonneg_of_mul_nonneg_right _ (sq_pos_of_pos hB)
  rw [← J_integral q z ht hB]
  exact sum_nonneg fun i _ => mul_nonneg (q.nonneg i) (integral_nonneg (fun _ => sq_nonneg _))

private theorem residual_pairing (h : ι → E) :
    (∫ y, pdf q z y * ∑ i, post q z y i * ⟪z i - mean q z y z, h i⟫) =
      ∑ i, q.prob i * ∫ x, ⟪score q z (z i + x), h i⟫ ∂γ := by
  have he (i : ι) (x : E) : z i - mean q z (z i + x) z = score q z (z i + x) - x := by
    rw [score_eq]
    abel
  have hn : MemLp (fun x : E => x) 2 γ := IsGaussian.memLp_two_id
  have hi (i : ι) : Integrable (fun x => ⟪z i - mean q z (z i + x) z, h i⟫) γ := by
    simp_rw [he]
    exact pair_int ((S_lp q z i).sub hn) (memLp_const (h i))
  have hs := test_sum q z (fun i y => ⟪z i - mean q z y z, h i⟫) hi
  simp only [mul_sum, ← mul_assoc, pdf_post]
  refine hs.symm.trans (sum_congr rfl fun i _ => ?_)
  have hz : (∫ x, ⟪x, h i⟫ ∂γ) = 0 := by
    have hu : Integrable (fun x : E => x) γ := IsGaussian.integrable_id
    simp only [real_inner_comm (h i) _, integral_inner hu, integral_id_stdGaussian,
      inner_zero_right]
  simp_rw [he, inner_sub_left]
  rw [integral_sub (pair_int (S_lp q z i) (memLp_const (h i))) (pair_int hn (memLp_const (h i))),
    hz, sub_zero]

theorem entropy_path {x : ℝ → ι → E} {h : ι → E} {u : ℝ} (hx : HasDerivAt x h u) :
    HasDerivAt (fun v => entropy q (x v))
      (∑ i, q.prob i * ∫ z, ⟪score q (x u) (x u i + z), h i⟫ ∂γ) u := by
  have hd := (entropy_derivative q hx (fun _ => 0)).2
  simp only [sub_zero, residual_pairing] at hd
  exact hd

private theorem H_differentiableAt {t : ℝ} (ht : 0 < t) :
    DifferentiableAt ℝ (fun w : (ι → E) × ℝ => H q w.1 w.2) (z, t) := by
  let G (w : (ι → E) × ℝ) :=
    2 * (entropy q ((√w.2)⁻¹ • w.1) + (Module.finrank ℝ E : ℝ) * log (√w.2)) -
      (Module.finrank ℝ E : ℝ) * (1 + log (2 * π))
  have hs : DifferentiableAt ℝ (fun w : (ι → E) × ℝ => √w.2) (z, t) :=
    (Real.hasDerivAt_sqrt ht.ne').differentiableAt.comp _ differentiableAt_snd
  have hp := (sqrt_pos.mpr ht).ne'
  have hu : DifferentiableAt ℝ (fun w : (ι → E) × ℝ => (√w.2)⁻¹ • w.1) (z, t) :=
    (hs.inv hp).smul differentiableAt_fst
  have hg : DifferentiableAt ℝ G (z, t) := by
    exact (differentiableAt_const _).mul
      (((differentiable_entropy q _).comp _ hu).add
      ((differentiableAt_const _).mul (hs.log hp))) |>.sub (differentiableAt_const _)
  apply hg.congr_of_eventuallyEq
  have hc : ContinuousAt (fun w : (ι → E) × ℝ => w.2) (z, t) := continuousAt_snd
  filter_upwards [hc.eventually (lt_mem_nhds ht)] with w hw
  change 0 < w.2 at hw
  rw [H, scaledEntropy_eq (sqrt_pos.mpr hw)]
  rfl

theorem H_centers {x : ℝ → ι → E} {h : ι → E} {u t : ℝ}
    (hx : HasDerivAt x h u) (ht : 0 < t) :
    HasDerivAt (fun v => H q (x v) t)
      (2 * ∑ i, q.prob i * ∫ z,
        ⟪(√t)⁻¹ • score q (units (√t) (x u)) ((√t)⁻¹ • x u i + z), h i⟫ ∂γ) u := by
  have ha := entropy_path q (hx.const_smul (√t)⁻¹)
  have he := ((ha.add_const ((Module.finrank ℝ E : ℝ) * log (√t))).const_mul 2).sub_const
    ((Module.finrank ℝ E : ℝ) * (1 + log (2 * π)))
  simp only [H, scaledEntropy_eq (sqrt_pos.mpr ht), real_inner_smul_left]
  simp only [Pi.smul_apply, real_inner_smul_right] at he
  exact he

/-- De Bruijn's identity with moving centers and varying scalar noise. -/
theorem H_path {x : ℝ → ι → E} {h : ι → E} {T : ℝ → ℝ} {u d : ℝ}
    (hx : HasDerivAt x h u) (hT : HasDerivAt T d u) (ht : 0 < T u) :
    HasDerivAt (fun v => H q (x v) (T v))
      (d * scaledFisher (√(T u)) q (x u) + 2 * ∑ i, q.prob i * ∫ z,
        ⟪(√(T u))⁻¹ • score q (units (√(T u)) (x u)) ((√(T u))⁻¹ • x u i + z), h i⟫ ∂γ) u := by
  have hd := (H_differentiableAt q (x u) ht).hasFDerivAt
  have hs := (hd.comp_hasDerivAt u ((hasDerivAt_const u (x u)).prodMk hT)).unique
    ((H_derivative q (x u) ht).comp u hT)
  have hfixed := hd.comp_hasDerivAt u (hx.prodMk (hasDerivAt_const u (T u)))
  have hc := hfixed.unique (H_centers q hx ht)
  have hfull := hd.comp_hasDerivAt u (hx.prodMk hT)
  rw [show (h, d) = ((0 : ι → E), d) + (h, (0 : ℝ)) by simp, map_add, hs, hc, mul_comm _ d] at hfull
  exact hfull

end Six.Heat
