import Letters.PrivateComparison
import Letters.SideEntropy

/-! The cost of the inactive coordinates in the common-message bound.
Keep a noisy copy of the inactive block. A volume-preserving subtraction
then allows a Gaussian comparison on the difference alone. -/

noncomputable section

namespace Letters.InactiveCap

open MeasureTheory ProbabilityTheory InformationTheory Real Entropy
open InformationDerivative ShiftLaw WithLp
open scoped ENNReal RealInnerProductSpace

variable {ι κ F H E : Type*} [Fintype ι] [Fintype κ]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]

section Basic

variable [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    (p : Law ι) (x : ι → F)

omit [FiniteDimensional ℝ F] in
private theorem pdf_measurable : Measurable (pdf p x) := by
  apply Continuous.measurable
  change Continuous (fun y => ∑ i, atom p x i y)
  exact continuous_finsetSum _ fun i _ => by unfold atom Score.component; fun_prop

private theorem noise_entropy :
    entropy p (0 : ι → F) =
      (Module.finrank ℝ F : ℝ) / 2 * (1 + log (2 * Real.pi)) := by
  have he : pdf p (0 : ι → F) = GaussianList.pdf 1 := by
    funext y
    change (∑ i, atom p (0 : ι → F) i y) = _
    simp only [GaussianBlock.atom_eq, Pi.zero_apply, sub_zero, ← Finset.sum_mul, p.total, one_mul]
  unfold entropy Entropy.loss
  rw [he, GaussianChannel.gaussian_entropy F one_pos, mul_one]

private theorem noise_moment (a : F) :
    (∫ y, ‖a + y‖^2 ∂stdGaussian F) = ‖a‖^2 + (Module.finrank ℝ F : ℝ) := by
  have hi : Integrable (fun y : F => y) (stdGaussian F) := IsGaussian.integrable_id
  have hj : Integrable (fun y : F => ‖y‖^2) (stdGaussian F) :=
    (memLp_two_iff_integrable_sq_norm measurable_id.aestronglyMeasurable).mp IsGaussian.memLp_two_id
  have ht := (hi.const_inner (𝕜 := ℝ) a).const_mul 2
  simp_rw [norm_add_sq_real]
  rw [integral_add ((integrable_const _).fun_add ht) hj, integral_add (integrable_const _) ht,
    integral_const, probReal_univ, one_smul, integral_const_mul, integral_inner hi,
    integral_id_stdGaussian, inner_zero_right, mul_zero, add_zero, MarkFisher.second]

private theorem atom_moment (i : ι) :
    (∫ y, atom p x i y * ‖y‖ ^ 2) = p.prob i * (‖x i‖ ^ 2 + (Module.finrank ℝ F : ℝ)) := by
  simp_rw [GaussianBlock.atom_eq, mul_assoc]
  rw [integral_const_mul, ← integral_add_left_eq_self
    (fun y => GaussianList.pdf 1 (y - x i) * ‖y‖ ^ 2) (x i)]
  simp only [add_sub_cancel_left]
  rw [← GaussianList.integral_gaussian one_pos (fun y => ‖x i + y‖ ^ 2),
    GaussianList.gaussian_one, noise_moment]

private theorem atom_finite (i : ι) : Integrable (fun y => atom p x i y * ‖y‖ ^ 2) := by
  have h := ((integrable_atom_second p x i).add
    ((integrable_atom p x i).mul_const (‖x i‖^2))).const_mul 2
  have hm : Continuous (atom p x i) := by unfold atom Score.component; fun_prop
  refine h.mono' (by fun_prop) (ae_of_all _ fun y => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (atom_nonneg _ _ _ _) (sq_nonneg _))]
  have hh := (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (y - x i) (x i)) 2).trans add_sq_le
  rw [sub_add_cancel] at hh
  exact (mul_le_mul_of_nonneg_left hh (atom_nonneg p x i y)).trans_eq (by simp only [Pi.add_apply]; ring)

private theorem mixture_moment :
    Integrable (fun y => ‖y‖ ^ 2) (output p x) ∧
    (∫ y, ‖y‖ ^ 2 ∂output p x) =
      (∑ i, p.prob i * ‖x i‖ ^ 2) + (Module.finrank ℝ F : ℝ) := by
  rw [integrable_output, integral_output]
  change Integrable (fun y => (∑ i, atom p x i y) * ‖y‖ ^ 2) ∧
    (∫ y, (∑ i, atom p x i y) * ‖y‖ ^ 2) = _
  simp_rw [Finset.sum_mul]
  refine ⟨integrable_finsetSum _ fun i _ => atom_finite p x i, ?_⟩
  rw [integral_finsetSum _ (fun i _ => atom_finite p x i)]
  simp only [atom_moment, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, p.total, one_mul]

private theorem entropy_test {f : F → ℝ} (hf : Measurable f) (hp : ∀ w, 0 < f w)
    (hn : (∫ w, f w) = 1) (hi : Integrable (fun w => -log (f w)) (output p x)) :
    entropy p x ≤ ∫ w, -log (f w) ∂output p x := by
  let : IsProbabilityMeasure (output p x) := output_probability _ _
  let : IsProbabilityMeasure (Empirical.output volume f) :=
    Empirical.output_probability (fun w => (hp w).le) hn
  have hl := (integrable_output p x (Entropy.loss p x)).mpr (integrable_pdf_loss p x x)
  have he := Smoothed.kl_of_densities (B := volume) (J := output p x)
    (R := Empirical.output volume f) (pdf_measurable p x) hf (pdf_pos _ _) hp rfl rfl hl hi
  rw [← sub_nonneg]
  have h := he.2
  rw [integral_output p x (fun y => -log (pdf p x y))] at h
  exact h ▸ ENNReal.toReal_nonneg

variable [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H]

private theorem preserves {f : F → H} (hf : Measurable f) (j : H → F)
    (hi : ∀ x y, ⟪f x,y⟫ = ⟪x,j y⟫) (hn : ∀ y, ‖j y‖^2 = ‖y‖^2) :
    (stdGaussian F).map f = stdGaussian H := by
  let : IsProbabilityMeasure ((stdGaussian F).map f) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  apply Measure.ext_of_charFun
  funext t
  rw [← show charFun (stdGaussian F) (j t) = charFun (stdGaussian H) t by
    rw [charFun_stdGaussian, charFun_stdGaussian, (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (hn t)],
    charFun_apply, charFun_apply, integral_map hf.aemeasurable (by fun_prop)]
  simp_rw [hi]

end Basic

section Geometry

private abbrev Aug (F H : Type*) := WithLp 2 (F × H)

private def prior (w : Aug F H) : F := w.ofLp.1

variable (U : F ≃ₗᵢ[ℝ] WithLp 2 (H × E))

private def replace (w : Aug F H) : F :=
  U.symm (toLp 2 (w.ofLp.2, active U w.ofLp.1))

private def diff (w : Aug F H) : H := w.ofLp.2 - inactive U w.ofLp.1

private def halfDiff (w : Aug F H) : H := (√2)⁻¹ • diff U w

omit [InnerProductSpace ℝ F] [InnerProductSpace ℝ H] in
private theorem prior_add (w z : Aug F H) : prior (w + z) = prior w + prior z := rfl

private theorem replace_add (w z : Aug F H) :
    replace U (w + z) = replace U w + replace U z := by
  rw [replace, replace, replace, ← map_add, ← toLp_add]
  change U.symm (toLp 2 (w.ofLp.2 + z.ofLp.2, active U (w.ofLp.1 + z.ofLp.1))) = _
  rw [map_add]
  rfl

private theorem halfDiff_add (w z : Aug F H) :
    halfDiff U (w + z) = halfDiff U w + halfDiff U z := by
  change (√2)⁻¹ • (w.ofLp.2 + z.ofLp.2 - inactive U (w.ofLp.1 + z.ofLp.1)) = _
  rw [map_add, add_sub_add_comm, smul_add]
  rfl

variable [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ F] [FiniteDimensional ℝ H] [BorelSpace F] [BorelSpace H]
    [NormedAddCommGroup F] [NormedAddCommGroup H] [InnerProductSpace ℝ F] [InnerProductSpace ℝ H] in
private theorem prior_meas : Measurable (prior : Aug F H → F) :=
  (measurable_ofLp 2 (F × H)).fst

omit [FiniteDimensional ℝ F] [FiniteDimensional ℝ H] in
private theorem replace_meas : Measurable (replace U) :=
  U.symm.continuous.measurable.comp ((measurable_toLp 2 (H × E)).comp
    ((measurable_ofLp 2 (F × H)).snd.prodMk ((active U).measurable.comp prior_meas)))

omit [FiniteDimensional ℝ F] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem diff_meas : Measurable (diff U) :=
  (measurable_ofLp 2 (F × H)).snd.sub ((inactive U).measurable.comp prior_meas)

omit [FiniteDimensional ℝ F] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem halfDiff_meas : Measurable (halfDiff U) :=
  (diff_meas U).const_smul (√2)⁻¹

private theorem prior_gaussian :
    (stdGaussian (Aug F H)).map prior = stdGaussian F := by
  refine preserves prior_meas (fun y => toLp 2 (y,(0 : H))) ?_ ?_
  · intro w y
    rw [prod_inner_apply, ofLp_toLp, inner_zero_right, add_zero]
    rfl
  · intro y
    rw [prod_norm_sq_eq_of_L2, WithLp.fst, WithLp.snd, ofLp_toLp, norm_zero, zero_pow (by decide : 2 ≠ 0), add_zero]

private theorem replace_gaussian :
    (stdGaussian (Aug F H)).map (replace U) = stdGaussian F := by
  let j := fun y : F => toLp 2 (U.symm (toLp 2 (0,active U y)), inactive U y)
  refine preserves (replace_meas U) j ?_ ?_
  · intro w y
    rw [← U.inner_map_map (replace U w) y, replace, U.apply_symm_apply, prod_inner_apply,
      ofLp_toLp, prod_inner_apply, show (j y).ofLp =
        (U.symm (toLp 2 (0,active U y)), inactive U y) from rfl,
      ← U.inner_map_map w.ofLp.1, U.apply_symm_apply, prod_inner_apply, ofLp_toLp,
      inner_zero_right, zero_add, add_comm]
    rfl
  · intro y
    unfold j
    rw [prod_norm_sq_eq_of_L2, WithLp.fst, WithLp.snd, ofLp_toLp, U.symm.norm_map, prod_norm_sq_eq_of_L2, WithLp.fst, WithLp.snd, ofLp_toLp,
      norm_zero, zero_pow (by decide : 2 ≠ 0), zero_add, ← U.norm_map y, prod_norm_sq_eq_of_L2,
      add_comm]
    rfl

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem halfDiff_gaussian :
    (stdGaussian (Aug F H)).map (halfDiff U) = stdGaussian H := by
  let j := fun y : H => (√2)⁻¹ • (toLp 2 (U.symm (toLp 2 (-y,(0 : E))), y) : Aug F H)
  refine preserves (halfDiff_meas U) j ?_ ?_
  · intro w y
    unfold j halfDiff diff
    rw [real_inner_smul_left, real_inner_smul_right, inner_sub_left, prod_inner_apply,
      ofLp_toLp, ← U.inner_map_map w.ofLp.1, U.apply_symm_apply, prod_inner_apply,
      ofLp_toLp, inner_neg_right, inner_zero_right, add_zero, add_comm, sub_eq_add_neg]
    rfl
  · intro y
    unfold j
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inv_pow, sq_sqrt (by norm_num),
      prod_norm_sq_eq_of_L2, WithLp.fst, WithLp.snd, ofLp_toLp, U.symm.norm_map, prod_norm_sq_eq_of_L2, WithLp.fst, WithLp.snd, ofLp_toLp,
      norm_neg, norm_zero]
    ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem shear :
    MeasurePreserving (fun w : Aug F H => (prior w, diff U w)) volume (volume.prod volume) := by
  have hh : MeasurePreserving (fun z : F × H => (z.1, z.2 - inactive U z.1))
      (volume.prod volume) (volume.prod volume) := by
    refine MeasurePreserving.skew_product (g := fun y z => z - inactive U y)
      (MeasurePreserving.id volume) ?_ ?_
    · exact measurable_snd.sub ((inactive U).measurable.comp measurable_fst)
    · exact ae_of_all _ fun _ => map_sub_right_eq_self volume _
  exact hh.comp (volume_preserving_ofLp F H)

end Geometry

section Test

variable [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H]
    (U : F ≃ₗᵢ[ℝ] WithLp 2 (H × E)) (p : Law ι) (z : ι → Aug F H)

private theorem prior_loss :
    Integrable (fun w => Entropy.loss p (prior ∘ z) (prior w)) (output p z) ∧
    (∫ w, Entropy.loss p (prior ∘ z) (prior w) ∂output p z) = entropy p (prior ∘ z) := by
  have hm := GaussianBlock.map_gaussian p z prior_meas prior_add prior_gaussian
  have hl : Measurable (Entropy.loss p (prior ∘ z)) := (pdf_measurable _ _).log.neg
  constructor
  · change Integrable (Entropy.loss p (prior ∘ z) ∘ prior) (output p z)
    rw [← integrable_map_measure hl.aestronglyMeasurable prior_meas.aemeasurable, hm,
      integrable_output]
    exact integrable_pdf_loss _ _ _
  · rw [← integral_map prior_meas.aemeasurable hl.aestronglyMeasurable, hm, integral_output]
    rfl

private theorem difference_moment :
    Integrable (fun w => ‖diff U w‖^2) (output p z) ∧
    (∫ w, ‖diff U w‖^2 ∂output p z) =
      (∑ i, p.prob i * ‖diff U (z i)‖^2) + 2 * (Module.finrank ℝ H : ℝ) := by
  have hm := GaussianBlock.map_gaussian p z (halfDiff_meas U) (halfDiff_add U)
    (halfDiff_gaussian U)
  have he (w : Aug F H) : ‖halfDiff U w‖^2 = (2:ℝ)⁻¹ * ‖diff U w‖ ^ 2 := by
    rw [halfDiff, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inv_pow, sq_sqrt (by norm_num)]
  obtain ⟨hi, h⟩ := mixture_moment p (halfDiff U ∘ z)
  rw [← hm] at hi h
  have hi' : Integrable (fun w => ‖halfDiff U w‖^2) (output p z) :=
    hi.comp_measurable (halfDiff_meas U)
  refine ⟨(hi'.const_mul 2).congr (ae_of_all _ fun w => ?_), ?_⟩
  · dsimp only
    rw [he, ← mul_assoc, mul_inv_cancel₀ (by norm_num : (2:ℝ) ≠ 0), one_mul]
  · rw [integral_map (halfDiff_meas U).aemeasurable (by fun_prop)] at h
    simp only [Function.comp_apply, he, integral_const_mul, mul_left_comm _ (2:ℝ)⁻¹,
      ← Finset.mul_sum] at h
    linarith

private def reference (C : ℝ) (w : Aug F H) :=
  pdf p (prior ∘ z) (prior w) * GaussianList.pdf C (diff U w)

private theorem normalized {C : ℝ} (hC : 0 < C) :
    (∫ w, reference U p z C w) = 1 := by
  have hf : Measurable (fun y : F × H => pdf p (prior ∘ z) y.1 * GaussianList.pdf C y.2) :=
    ((pdf_measurable _ _).comp measurable_fst).mul
      ((GaussianList.continuous_pdf C).measurable.comp measurable_snd)
  unfold reference
  rw [← integral_map (shear U).measurable.aemeasurable hf.aestronglyMeasurable,
    (shear U).map_eq, integral_prod_mul, integral_pdf, GaussianList.integral_pdf hC, one_mul]

private theorem upper {C : ℝ} (hC : 0 < C) :
    entropy p z ≤ entropy p (prior ∘ z) +
      ((∑ i, p.prob i * ‖diff U (z i)‖^2) + 2 * (Module.finrank ℝ H : ℝ)) / (2*C) +
      (Module.finrank ℝ H : ℝ)/2 * log (2 * Real.pi * C) := by
  let : IsProbabilityMeasure (output p z) := output_probability _ _
  have hf : Measurable (reference U p z C) :=
    ((pdf_measurable _ _).comp prior_meas).mul
      ((GaussianList.continuous_pdf C).measurable.comp (diff_meas U))
  have hp (w) : 0 < reference U p z C w := mul_pos (pdf_pos _ _ _) (GaussianList.pdf_pos hC _)
  let c := (Module.finrank ℝ H : ℝ) / 2 * log (2 * Real.pi * C)
  have he (w) : -log (reference U p z C w) =
      Entropy.loss p (prior ∘ z) (prior w) + ‖diff U w‖^2 / (2*C) + c := by
    rw [reference, log_mul (pdf_pos _ _ _).ne' (GaussianList.pdf_pos hC _).ne',
      GaussianList.pdf, log_div (exp_pos _).ne'
        (show GaussianList.mass H C ≠ 0 by unfold GaussianList.mass; positivity),
      log_exp, GaussianList.mass, log_rpow (by positivity)]
    unfold Entropy.loss c
    ring
  obtain ⟨hi, h⟩ := prior_loss p z
  obtain ⟨hj, h'⟩ := difference_moment U p z
  have ht := (hi.fun_add (hj.div_const (2*C))).fun_add (integrable_const c)
  have ht' : Integrable (fun w => -log (reference U p z C w)) (output p z) :=
    ht.congr (ae_of_all _ fun w => (he w).symm)
  refine (entropy_test p z hf hp (normalized U p z hC) ht').trans_eq ?_
  simp_rw [he]
  rw [integral_add (hi.fun_add (hj.div_const _)) (integrable_const c),
    integral_add hi (hj.div_const _), integral_div, h, h', integral_const, probReal_univ, one_smul]

end Test

section Estimate

variable [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (U : F ≃ₗᵢ[ℝ] WithLp 2 (H × E))

/-- Two lists of centers have the same active coordinates. A noisy copy
of the inactive coordinates from the second list bounds the increase
in entropy on replacing them by the first list's coordinates. -/
theorem replacement_cap {C : ℝ} (hC : 0 < C) (p : Law ι) (Y T : ι → F)
    (h : ∀ i, active U (Y i) = active U (T i)) :
    2 * (entropy p Y - entropy p T) ≤ (Module.finrank ℝ H : ℝ) * log C +
      ((∑ i, p.prob i * ‖inactive U (Y i) - inactive U (T i)‖^2) +
        (Module.finrank ℝ H : ℝ) * (2-C)) / C := by
  let z := fun i => (toLp 2 (T i, inactive U (Y i)) : Aug F H)
  have hy : replace U ∘ z = Y := by
    funext i
    change U.symm (toLp 2 (inactive U (Y i), active U (T i))) = _
    rw [← h i]
    exact U.symm_apply_apply _
  have ht : prior ∘ z = T := rfl
  have hd (i) : diff U (z i) = inactive U (Y i) - inactive U (T i) := rfl
  have hn : Module.finrank ℝ (Aug F H) = Module.finrank ℝ F + Module.finrank ℝ H := by
    rw [(WithLp.linearEquiv 2 ℝ (F × H)).finrank_eq, Module.finrank_prod]
  have hl := PrivateComparison.projection_single p z (replace_meas U) (replace_add U)
    (replace_gaussian U)
  rw [hy, noise_entropy, noise_entropy, hn, Nat.cast_add] at hl
  have hu := upper U p z hC
  simp only [ht, hd, log_mul (show 2 * Real.pi ≠ 0 by positivity) hC.ne'] at hu
  let M := ∑ i, p.prob i * ‖inactive U (Y i) - inactive U (T i)‖^2
  have he : (M + (Module.finrank ℝ H : ℝ) * (2-C)) / C =
      2 * ((M + 2 * (Module.finrank ℝ H : ℝ)) / (2*C)) - (Module.finrank ℝ H : ℝ) := by
    field_simp
    ring
  rw [he]
  unfold M
  linarith only [hl,hu]

end Estimate

end Letters.InactiveCap

namespace Letters.ShiftLaw

open Real Entropy WithLp

variable {ι κ F H E : Type*} [Fintype ι] [Fintype κ]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (U : F ≃ₗᵢ[ℝ] WithLp 2 (H × E))

/-- The extra cost of the inactive coordinates, in doubled nats.
The comparison variance C is free, so it can be fixed before averaging
over common labels. No positive dimension assumption is needed. -/
theorem inactive_cap {s C : ℝ} (hs : 0 < s) (hC : 0 < C) (p : Law ι) (x : ι → F)
    (q : Law κ) (v : κ → F) :
    2 * (scaledEntropy s (mix p q) (fun ij => x ij.1 + v ij.2) - scaledEntropy s q v -
      observedInfo U s p x q v) ≤
      (Module.finrank ℝ H : ℝ) * log (C/s^2) +
      ((∑ i, p.prob i * ‖inactive U (x i)‖^2) +
        (Module.finrank ℝ H : ℝ) * (2*s^2-C)) / C := by
  let Y := units s (fun ij : ι × κ => x ij.1 + v ij.2)
  let T := units s (fun ij : ι × κ => v ij.2 + projectActive U (x ij.1))
  have ha (ij) : active U (Y ij) = active U (T ij) := by
    simp only [Y, T, units, map_smul, map_add, active_projectActive, add_comm]
  have hd (ij) : inactive U (Y ij) - inactive U (T ij) = s⁻¹ • inactive U (x ij.1) := by
    simp only [Y, T, units, map_smul, map_add, inactive_projectActive, smul_zero, add_zero, smul_add,
      add_sub_cancel_right]
  let M := ∑ i, p.prob i * ‖inactive U (x i)‖^2
  have hm : (∑ ij, (mix p q).prob ij * ‖inactive U (Y ij) - inactive U (T ij)‖^2) =
      M / s^2 := by
    unfold M
    rw [Fintype.sum_prod_type, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hd, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inv_pow, mix,
      ← Finset.sum_mul, ← Finset.mul_sum, q.total, mul_one]
    ring
  have h := InactiveCap.replacement_cap U (show 0 < C/s^2 by positivity) (mix p q) Y T ha
  have he : (M / s^2 + (Module.finrank ℝ H : ℝ) * (2 - C/s^2)) / (C/s^2) =
      (M + (Module.finrank ℝ H : ℝ) * (2*s^2-C)) / C := by
    field_simp
  rw [hm, he] at h
  rw [observedInfo_entropy U hs, sub_sub_sub_cancel_right, scaledEntropy_eq hs,
    scaledEntropy_eq hs, add_sub_add_right_eq_sub]
  exact h

end Letters.ShiftLaw
