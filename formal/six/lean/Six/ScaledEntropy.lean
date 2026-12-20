import Six.Basic
import Letters.ConditionalShift
import Letters.GaussianBlock

/-! Cross entropy for finite mixtures at two different Gaussian noise
scales. The centers and their probability laws may be unrelated. -/
noncomputable section

namespace Six

open Letters Letters.Channel Letters.Channel.GaussianInputs Letters.Entropy
open Letters.ShiftLaw MeasureTheory ProbabilityTheory Real
open scoped ENNReal

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {n : ℕ} {s t : ℝ}

private theorem rescale_pdf (hs : 0 < s) (y : Space n) :
    GaussianList.pdf 1 (s⁻¹ • y) / s ^ Module.finrank ℝ (Space n) =
      GaussianList.pdf (s^2) y := by
  have hm : GaussianList.mass (Space n) (s^2) =
      GaussianList.mass (Space n) 1 * s ^ Module.finrank ℝ (Space n) := by
    unfold GaussianList.mass
    rw [mul_one, mul_rpow (by positivity) (sq_nonneg _), ← rpow_two s, ← rpow_mul hs.le,
      show 2 * ((Module.finrank ℝ (Space n) : ℝ) / 2) = Module.finrank ℝ (Space n) by ring,
      rpow_natCast]
  unfold GaussianList.pdf
  rw [hm, div_div, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  ring_nf

theorem scaledPdf_sum_normal (hs : 0 < s) (p : Law ι) (x : ι → Space n) (y : Space n) :
    scaledPdf s p x y = ∑ i, p.prob i * GaussianList.pdf (s^2) (y-x i) := by
  change (∑ i, atom p (units s x) i (s⁻¹ • y)) / s ^ Module.finrank ℝ (Space n) = _
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [GaussianBlock.atom_eq, units, ← smul_sub, mul_div_assoc, rescale_pdf hs]

/-- The negative log density has at most quadratic growth. One component
of positive mass gives the lower bound on the density. -/
private theorem scaled_loss_bound (hs : 0 < s) (q : Law κ) (z : κ → Space n) :
    ∃ (j : κ) (C : ℝ), ∀ y, |log (scaledPdf s q z y)| ≤ C + ‖y-z j‖^2/(2*s^2) := by
  obtain ⟨j,hj⟩ : ∃ j, 0 < q.prob j := by
    by_contra! h
    have hh := Finset.sum_nonpos (s := Finset.univ) (fun i _ => h i)
    rw [q.total] at hh
    norm_num at hh
  let m := GaussianList.mass (Space n) (s^2)
  have hm : 0 < m := by unfold m GaussianList.mass; positivity
  refine ⟨j, |log (1/m)| + |log (q.prob j/m)|, fun y => ?_⟩
  have hlo : q.prob j * GaussianList.pdf (s^2) (y-z j) ≤ scaledPdf s q z y := by
    rw [scaledPdf_sum_normal hs]
    exact Finset.single_le_sum (f := fun i => q.prob i * GaussianList.pdf (s^2) (y-z i))
      (fun i _ => mul_nonneg (q.nonneg i) (GaussianList.pdf_pos (by positivity) _).le)
      (Finset.mem_univ _)
  have hhi : scaledPdf s q z y ≤ 1/m := by
    rw [scaledPdf_sum_normal hs]
    calc
      _ ≤ ∑ i, q.prob i * (1/m) := by
        refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (q.nonneg i)
        exact div_le_div_of_nonneg_right (exp_le_one_iff.mpr (by
          exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))) hm.le
      _ = _ := by rw [← Finset.sum_mul, q.total, one_mul]
  have hl := log_le_log (mul_pos hj (GaussianList.pdf_pos (by positivity) _)) hlo
  rw [show q.prob j * GaussianList.pdf (s^2) (y-z j) =
       q.prob j/m * exp (-‖y-z j‖^2/(2*s^2)) by unfold GaussianList.pdf m; ring,
       log_mul (by positivity) (exp_pos _).ne', log_exp, neg_div] at hl
  have hu := log_le_log (scaledPdf_pos hs q z y) hhi
  apply abs_le.mpr
  constructor
  · linarith only [hl, abs_nonneg (log (1/m)), neg_le_abs (log (q.prob j/m))]
  · have hh : 0 ≤ ‖y-z j‖^2/(2*s^2) := by positivity
    linarith only [hu, hh, abs_nonneg (log (q.prob j/m)), le_abs_self (log (1/m))]

theorem scaled_int (hs : 0 < s) (q : Law κ) (z : κ → Space n)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : Ω → Space n} (hf : MemLp f 2 μ) :
    Integrable (fun w => -Real.log (scaledPdf s q z (f w))) μ := by
  obtain ⟨j,C,hC⟩ := scaled_loss_bound hs q z
  have hf' := hf.sub (memLp_const (z j))
  have hi := (memLp_two_iff_integrable_sq_norm hf'.aestronglyMeasurable).mp hf'
  have hm : Measurable (scaledPdf s q z) := by
    unfold scaledPdf Entropy.pdf Score.density Score.component
    fun_prop
  refine ((integrable_const C).add (hi.div_const (2*s^2))).mono'
    (hm.log.neg.comp_aemeasurable hf.aestronglyMeasurable.aemeasurable).aestronglyMeasurable ?_
  filter_upwards with w
  rw [norm_neg, Real.norm_eq_abs]
  exact hC _

private theorem scaled_component (hs : 0 < s) (x : Space n) (f : Space n → ℝ)
    (hi : Integrable (fun w => f (x+w)) (normal n (s^2))) :
    Integrable (fun y => GaussianList.pdf (s^2) (y-x) * f y) ∧
    (∫ y, GaussianList.pdf (s^2) (y-x) * f y) = ∫ w, f (x+w) ∂normal n (s^2) := by
  have hs2 := pow_pos hs 2
  rw [normal, ← GaussianList.gaussian_eq_map _ hs2, GaussianList.gaussian, Empirical.output] at hi ⊢
  have hm := (GaussianList.continuous_pdf (E := Space n) (s^2)).measurable.ennreal_ofReal
  have hn : ∀ᵐ w : Space n ∂volume, ENNReal.ofReal (GaussianList.pdf (s^2) w) < ⊤ :=
    ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  rw [integrable_withDensity_iff_integrable_smul' hm hn] at hi
  rw [integral_withDensity_eq_integral_toReal_smul hm hn]
  simp only [ENNReal.toReal_ofReal (GaussianList.pdf_pos hs2 _).le, smul_eq_mul] at hi ⊢
  constructor
  · simpa only [add_sub_cancel] using hi.comp_sub_right x
  · rw [← integral_add_left_eq_self (fun y => GaussianList.pdf (s^2) (y-x) * f y) x]
    simp only [add_sub_cancel_left]

/-- Integrating a test under the density is the same as first drawing
a center and then adding an independent Gaussian of variance s². -/
theorem scaled_test (hs : 0 < s) (p : Law ι) (x : ι → Space n) (f : Space n → ℝ)
    (hi : ∀ i, Integrable (fun w => f (x i+w)) (normal n (s^2))) :
    Integrable (fun y => scaledPdf s p x y * f y) ∧
      (∫ y, scaledPdf s p x y * f y) = ∑ i, p.prob i * ∫ w, f (x i+w) ∂normal n (s^2) := by
  have h (i : ι) := scaled_component hs (x i) f (hi i)
  have he (y : Space n) : scaledPdf s p x y * f y =
      ∑ i, p.prob i * (GaussianList.pdf (s^2) (y-x i) * f y) := by
    rw [scaledPdf_sum_normal hs, Finset.sum_mul]
    simp only [mul_assoc]
  simp_rw [he]
  refine ⟨integrable_finsetSum _ (fun i _ => (h i).1.const_mul _), ?_⟩
  rw [integral_finsetSum _ (fun i _ => (h i).1.const_mul _)]
  simp_rw [integral_const_mul, fun i => (h i).2]

private theorem scaled_cross (hs : 0 < s) (ht : 0 < t)
    (p : Law ι) (x : ι → Space n) (q : Law κ) (z : κ → Space n) :
    Integrable (fun y => scaledPdf s p x y * -log (scaledPdf t q z y)) ∧
      (∫ y, scaledPdf s p x y * -log (scaledPdf t q z y)) =
        ∑ i, p.prob i * ∫ w, -log (scaledPdf t q z (x i+w)) ∂normal n (s^2) := by
  have hn : MemLp (fun w => w) 2 (normal n (s^2)) :=
    (memLp_two_iff_integrable_sq_norm measurable_id.aestronglyMeasurable).mpr (normal_energy n (s^2))
  exact scaled_test hs p x (fun y => -log (scaledPdf t q z y)) fun i =>
    scaled_int ht q z ((memLp_const (x i)).add hn)

theorem scaled_eq (hs : 0 < s) (p : Law ι) (x : ι → Space n) :
    scaledEntropy s p x =
      ∑ i, p.prob i * ∫ w, -log (scaledPdf s p x (x i+w)) ∂normal n (s^2) :=
  (scaled_cross hs hs p x p x).2

/-- Gibbs' inequality with distinct centers, weights and scales in the two
mixtures. The expectation on the right uses the first mixture only. -/
theorem scaled_upper (hs : 0 < s) (ht : 0 < t)
    (p : Law ι) (x : ι → Space n) (q : Law κ) (z : κ → Space n) :
    scaledEntropy s p x ≤
      ∑ i, p.prob i * ∫ w, -log (scaledPdf t q z (x i+w)) ∂normal n (s^2) := by
  obtain ⟨hit,het⟩ := scaled_cross hs ht p x q z
  have his := (scaled_cross hs hs p x p x).1
  have h₁ := Integrable.of_integral_ne_zero ((integral_scaledPdf hs p x).trans_ne one_ne_zero)
  have h₂ := Integrable.of_integral_ne_zero ((integral_scaledPdf ht q z).trans_ne one_ne_zero)
  rw [← het, scaledEntropy]
  calc
    _ ≤ ∫ y, scaledPdf s p x y * -log (scaledPdf t q z y) +
          (scaledPdf t q z y - scaledPdf s p x y) := by
      refine integral_mono his (hit.add (h₂.sub h₁)) ?_
      intro y
      have hy := scaledPdf_pos hs p x y
      have hz := scaledPdf_pos ht q z y
      have h := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hz hy)) hy.le
      rw [log_div hz.ne' hy.ne', mul_sub, mul_sub, mul_div_cancel₀ _ hy.ne'] at h
      linarith only [h]
    _ = _ := by
      rw [integral_add hit (h₂.sub' h₁), integral_sub h₂ h₁, integral_scaledPdf ht,
        integral_scaledPdf hs, sub_self, add_zero]

end Six
