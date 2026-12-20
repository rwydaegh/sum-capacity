import Letters.ConditionalShift
import Letters.InformationDerivative
import Letters.Heated
import Letters.Standard
import Letters.MarkFisher

/-! Fisher information after adding independent Gaussian noise.
We pair the final score with a linear combination of the initial score
and the fresh noise. A regression identity and a rotation of the two
noises evaluate that pairing. The mixture may have repeated centers
and zero weights. -/

noncomputable section
namespace Letters.ShiftLaw
open MeasureTheory ProbabilityTheory Entropy Finset Real
open scoped RealInnerProductSpace

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace Blachman

private theorem pair_int {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → E} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun x => ⟪f x, g x⟫) μ :=
  (hf.norm.integrable_mul hg.norm).mono'
    (hf.aestronglyMeasurable.inner hg.aestronglyMeasurable)
    (ae_of_all _ fun _ => norm_inner_le_norm _ _)

variable (q : Law ι) (z : ι → E)

private theorem atom_add (i : ι) (x : E) :
    atom q z i (z i + x) = q.prob i * GaussianList.pdf 1 x := by
  unfold atom Score.component GaussianList.pdf GaussianList.mass
  rw [add_sub_cancel_left]
  change q.prob i / (Real.pi / (2 : ℝ)⁻¹) ^ ((Module.finrank ℝ E : ℝ) / 2) *
    exp (-(2 * 1)⁻¹ * ‖x‖ ^ 2) = _
  rw [show -(2 * (1 : ℝ))⁻¹ * ‖x‖ ^ 2 = -‖x‖ ^ 2 / (2 * 1) by ring,
    show Real.pi / (2 : ℝ)⁻¹ = 2 * Real.pi * 1 by ring]
  ring

private def S (i : ι) (x : E) := score q z (z i + x)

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
local notation "γ₂" => Measure.prod (stdGaussian E) (stdGaussian E)

private theorem score_lp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : Ω → E} (hf : MemLp f 2 μ) :
    MemLp (fun x => score q z (f x)) 2 μ := by
  refine (hf.norm.add (memLp_const ‖z‖)).mono'
    ((measurable_score q z).comp_aemeasurable hf.aestronglyMeasurable.aemeasurable).aestronglyMeasurable ?_
  exact ae_of_all _ fun _ => bound_score q z _

private theorem S_lp (i : ι) : MemLp (S q z i) 2 γ :=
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

private theorem score_energy :
    (∑ i, q.prob i * ∫ x, ‖S q z i x‖ ^ 2 ∂γ) = fisher q z := by
  refine (test_sum q z (fun _ y => ‖score q z y‖ ^ 2)
    (fun i => (S_lp q z i).norm.integrable_sq)).trans ?_
  simp_rw [← sum_mul]
  rfl

/-- The mixture score and the noise have the same pairing with any
square-integrable function of the noisy sample. -/
private theorem test_score (g : E → E) (hg : ∀ i, MemLp (fun x => g (z i + x)) 2 γ) :
    (∑ i, q.prob i * ∫ x, ⟪S q z i x, g (z i + x)⟫ ∂γ) =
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

private theorem noise_score :
    (∑ i, q.prob i * ∫ x, ⟪x, S q z i x⟫ ∂γ) = fisher q z := by
  refine Eq.trans (test_score q z (score q z) (S_lp q z)).symm ?_
  simp only [S, real_inner_self_eq_norm_sq]
  exact score_energy q z

section Rotation

variable {a b c d : ℝ} {f g : E → E}

private def R (a b : ℝ) (p : E × E) := a • p.1 + b • p.2
private def T (a b : ℝ) (p : E × E) := (R a b p, b • p.1 - a • p.2)

private theorem T_law (hab : a ^ 2 + b ^ 2 = 1) : HasLaw (T a b) γ₂ γ₂ :=
  Heated.rotation measurePreserving_fst.hasLaw measurePreserving_snd.hasLaw
    (indepFun_prod measurable_id measurable_id) hab

private theorem R_law (hab : a ^ 2 + b ^ 2 = 1) : HasLaw (R a b) γ γ₂ :=
  measurePreserving_fst.hasLaw.fun_comp (T_law hab)

private theorem first_noise : MemLp (fun p : E × E => p.1) 2 γ₂ :=
  (IsGaussian.memLp_two_id (μ := γ)).comp_fst γ

private theorem fresh_noise : MemLp (fun p : E × E => p.2) 2 γ₂ :=
  (IsGaussian.memLp_two_id (μ := γ)).comp_snd γ

private theorem orthogonal (hf : MemLp f 2 γ) :
    (∫ p : E × E, ⟪f p.1, p.2⟫ ∂γ₂) = 0 := by
  rw [integral_prod _ (pair_int (hf.comp_fst γ) fresh_noise)]
  have he (x : E) : (∫ y : E, ⟪f x, y⟫ ∂γ) = 0 := by
    have hi : Integrable (fun y => y) γ := IsGaussian.integrable_id
    rw [integral_inner hi, integral_id_stdGaussian, inner_zero_right]
  simp only [he, integral_zero]

private theorem rotated_pair (hab : a ^ 2 + b ^ 2 = 1) (hcd : a * c + b * d = 1)
    (hg : MemLp g 2 γ) :
    c * (∫ p : E × E, ⟪p.1, g (R a b p)⟫ ∂γ₂) +
      d * (∫ p : E × E, ⟪p.2, g (R a b p)⟫ ∂γ₂) =
      ∫ x, ⟪x, g x⟫ ∂γ := by
  have hh : MemLp (fun p => g (R a b p)) 2 γ₂ := (R_law hab).memLp_comp hg
  have hi : Integrable (fun p : E × E => ⟪p.1, g p.1⟫) γ₂ :=
    (pair_int (IsGaussian.memLp_two_id (μ := γ)) hg).comp_fst γ
  have hj := (pair_int (hg.comp_fst γ) fresh_noise).const_mul (b * c - a * d)
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add ((pair_int first_noise hh).const_mul c) ((pair_int fresh_noise hh).const_mul d)]
  calc
    _ = ∫ p : E × E, ⟪p.1, g p.1⟫ + (b * c - a * d) * ⟪g p.1, p.2⟫ ∂γ₂ := by
      refine Eq.trans ?_ ((T_law hab).integral_comp (hi.fun_add hj).aestronglyMeasurable)
      refine integral_congr_ae (ae_of_all _ fun p => ?_)
      dsimp only [T, Function.comp_apply]
      rw [real_inner_comm (b • p.1 - a • p.2) (g (R a b p))]
      simp only [R, inner_add_left, inner_sub_left, real_inner_smul_left]
      let y := g (a • p.1 + b • p.2)
      change c * ⟪p.1, y⟫ + d * ⟪p.2, y⟫ = _
      linear_combination
        -(c * ⟪p.1, y⟫ + d * ⟪p.2, y⟫) * hab +
        (a * ⟪p.1, y⟫ + b * ⟪p.2, y⟫) * hcd
    _ = _ := by
      rw [integral_add hi hj, integral_const_mul, orthogonal hg, mul_zero, add_zero,
        integral_fun_fst (fun x => ⟪x, g x⟫), probReal_univ, one_smul]

private theorem combo_energy (hf : MemLp f 2 γ) (c d : ℝ) :
    (∫ p : E × E, ‖c • f p.1 + d • p.2‖ ^ 2 ∂γ₂) =
      c ^ 2 * (∫ x, ‖f x‖ ^ 2 ∂γ) + d ^ 2 * Module.finrank ℝ E := by
  have he (x y : E) : ‖c • x + d • y‖ ^ 2 =
      c ^ 2 * ‖x‖ ^ 2 + (2 * c * d) * ⟪x, y⟫ + d ^ 2 * ‖y‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      mul_pow, mul_pow, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right]
    ring
  have hi := (hf.norm.integrable_sq.comp_fst γ).const_mul (c ^ 2)
  have hj := (pair_int (hf.comp_fst γ) fresh_noise).const_mul (2 * c * d)
  have hk := (fresh_noise (E := E)).norm.integrable_sq.const_mul (d ^ 2)
  simp_rw [he]
  rw [integral_add (hi.fun_add hj) hk, integral_add hi hj, integral_const_mul,
    integral_const_mul, integral_const_mul, orthogonal hf, mul_zero, add_zero,
    integral_fun_fst (fun x => ‖f x‖ ^ 2), integral_fun_snd (fun y : E => ‖y‖ ^ 2),
    probReal_univ, one_smul, one_smul, MarkFisher.second]

private theorem combo_bound (hab : a ^ 2 + b ^ 2 = 1) (c d : ℝ)
    (hf : MemLp f 2 γ) (hg : MemLp g 2 γ) :
    2 * (c * (∫ p : E × E, ⟪f p.1, g (R a b p)⟫ ∂γ₂) +
      d * (∫ p : E × E, ⟪p.2, g (R a b p)⟫ ∂γ₂)) ≤
      c ^ 2 * (∫ x, ‖f x‖ ^ 2 ∂γ) + d ^ 2 * Module.finrank ℝ E +
        ∫ x, ‖g x‖ ^ 2 ∂γ := by
  let W := fun p : E × E => c • f p.1 + d • p.2
  let G := fun p : E × E => g (R a b p)
  have hw : MemLp W 2 γ₂ := ((hf.comp_fst γ).const_smul c).add (fresh_noise.const_smul d)
  have hh : MemLp G 2 γ₂ := (R_law hab).memLp_comp hg
  have he : (∫ p, ⟪W p, G p⟫ ∂γ₂) = c * (∫ p, ⟪f p.1, G p⟫ ∂γ₂) +
      d * (∫ p, ⟪p.2, G p⟫ ∂γ₂) := by
    simp only [W, inner_add_left, real_inner_smul_left]
    rw [integral_add ((pair_int (hf.comp_fst γ) hh).const_mul _) ((pair_int fresh_noise hh).const_mul _),
      integral_const_mul, integral_const_mul]
  have hi : 2 * (∫ p, ⟪W p, G p⟫ ∂γ₂) ≤ (∫ p, ‖W p‖ ^ 2 ∂γ₂) + ∫ p, ‖G p‖ ^ 2 ∂γ₂ := by
    rw [← integral_const_mul, ← integral_add hw.norm.integrable_sq hh.norm.integrable_sq]
    refine integral_mono ((pair_int hw hh).const_mul _) (hw.norm.integrable_sq.fun_add
      hh.norm.integrable_sq) fun p => ?_
    have h := sq_nonneg ‖W p - G p‖
    rw [norm_sub_sq_real] at h
    linarith
  have he' : (∫ p, ‖G p‖ ^ 2 ∂γ₂) = ∫ x, ‖g x‖ ^ 2 ∂γ :=
    (R_law hab).integral_comp hg.norm.integrable_sq.aestronglyMeasurable
  rw [he, he'] at hi
  unfold W at hi
  rw [combo_energy hf] at hi
  exact hi

end Rotation

variable {a b c d : ℝ}

omit [BorelSpace E] in
private theorem freeze (H : ι → E × E → ℝ) (hi : ∀ i, Integrable (H i) γ₂) :
    (∑ i, q.prob i * ∫ p, H i p ∂γ₂) =
      ∫ w, ∑ i, q.prob i * ∫ x, H i (x,w) ∂γ ∂γ := by
  rw [integral_finsetSum _ (fun i _ => (hi i).integral_prod_right.const_mul (q.prob i))]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_prod_symm _ (hi i), integral_const_mul]

/-- The extra observation is a function of the first observation and an
independent noise. At each fixed noise value it is a valid score test. -/
private theorem test_later (hab : a ^ 2 + b ^ 2 = 1) :
    (∑ i, q.prob i * ∫ p : E × E, ⟪S q z i p.1, S q (a • z) i (R a b p)⟫ ∂γ₂) =
      ∑ i, q.prob i * ∫ p : E × E, ⟪p.1, S q (a • z) i (R a b p)⟫ ∂γ₂ := by
  have hh (i : ι) : MemLp (fun p => S q (a • z) i (R a b p)) 2 γ₂ :=
    (R_law hab).memLp_comp (S_lp q _ i)
  rw [freeze q _ (fun i => pair_int ((S_lp q z i).comp_fst γ) (hh i)),
    freeze q _ (fun i => pair_int first_noise (hh i))]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  let g (y : E) := score q (a • z) (a • y + b • w)
  have hg (i : ι) : MemLp (fun x => g (z i + x)) 2 γ :=
    score_lp q (a • z) ((((memLp_const (z i)).add IsGaussian.memLp_two_id).const_smul a).add
      (memLp_const (b • w)))
  simpa only [g, smul_add, add_assoc, S, Pi.smul_apply, R] using test_score q z g hg

private theorem average_bound (X Y Z U V W : ι → ℝ) (c d m : ℝ)
    (htest : ∑ i, q.prob i * X i = ∑ i, q.prob i * Y i)
    (hrot : ∀ i, c * Y i + d * Z i = W i)
    (hcmp : ∀ i, 2 * (c * X i + d * Z i) ≤ c ^ 2 * U i + d ^ 2 * m + V i) :
    2 * (∑ i, q.prob i * W i) ≤
      c ^ 2 * (∑ i, q.prob i * U i) + d ^ 2 * m + ∑ i, q.prob i * V i := by
  calc
    _ = ∑ i, q.prob i * (2 * (c * X i + d * Z i)) := by
      simp only [← hrot, mul_left_comm (q.prob _) 2, mul_add (q.prob _),
        sum_add_distrib, mul_left_comm (q.prob _) c, ← mul_sum, htest]
    _ ≤ ∑ i, q.prob i * (c ^ 2 * U i + d ^ 2 * m + V i) :=
      sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hcmp i) (q.nonneg i)
    _ = _ := by
      simp only [mul_add (q.prob _), sum_add_distrib, mul_left_comm (q.prob _) (c ^ 2),
        ← mul_sum, ← sum_mul (a := d ^ 2 * m), q.total, one_mul]

/-- At unit noise, the later experiment has attenuated centers. The
condition on c and d makes the combined test pair like the final score. -/
private theorem attenuate (hab : a ^ 2 + b ^ 2 = 1) (hcd : a * c + b * d = 1) :
    fisher q (a • z) ≤ c ^ 2 * fisher q z + d ^ 2 * Module.finrank ℝ E := by
  have h := average_bound q _ _ _ _ _ _ c d (Module.finrank ℝ E)
    (test_later q z hab) (fun i => rotated_pair hab hcd (S_lp q (a • z) i))
    (fun i => combo_bound hab c d (S_lp q z i) (S_lp q (a • z) i))
  rw [noise_score, score_energy, score_energy] at h
  linarith

end Blachman

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Blachman's bound for a finite Gaussian mixture after an independent
Gaussian increment of variance t. The parameter s is the original
standard deviation. The weights on the two scores are B/(B+t) and t/(B+t). -/
theorem blachman (q : Law ι) (z : ι → E) {s t B : ℝ}
    (hs : 0 < s) (ht : 0 < t) (hB : 0 < B) :
    scaledFisher (√(s ^ 2 + t)) q z ≤ (B / (B + t)) ^ 2 * scaledFisher s q z +
      t * Module.finrank ℝ E / (B + t) ^ 2 := by
  let r := √(s ^ 2 + t)
  have hr : 0 < r := by unfold r; positivity
  have hr' : r ^ 2 = s ^ 2 + t := sq_sqrt (by positivity)
  have hab : (s / r) ^ 2 + (√t / r) ^ 2 = 1 := by
    rw [div_pow, div_pow, sq_sqrt ht.le, ← add_div, hr', div_self (by positivity)]
  have hcd : s / r * (B / (B + t) * (r / s)) + √t / r * (√t / (B + t) * r) = 1 := by
    field_simp
    rw [sq_sqrt ht.le]
  have h := Blachman.attenuate q (units s z) hab hcd
  have he : (s / r) • units s z = units r z := by
    funext i
    rw [Pi.smul_apply, units, units, smul_smul]
    congr 1
    field_simp
  rw [he] at h
  rw [scaledFisher_eq hr, scaledFisher_eq hs]
  refine (div_le_div_of_nonneg_right h (sq_nonneg r)).trans_eq ?_
  rw [add_div, mul_pow (√t / _), div_pow (√t), sq_sqrt ht.le]
  field_simp

end Letters.ShiftLaw
