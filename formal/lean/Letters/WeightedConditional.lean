import Letters.GaussianBlock
import Letters.WeightedShift
import Letters.ConditionalShift
import Letters.WeightedMixture
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! Conditional shifts with a common, possibly anisotropic covariance at
each label. Its inverse noise factor may vary measurably with the label.
In coordinates with unit component covariance, the physical Fisher trace
weights the score by the adjoint of the inverse factor. -/

noncomputable section

namespace Letters.ShiftLaw

open Real MeasureTheory Entropy Filter Finset
open scoped Classical RealInnerProductSpace

variable {ι κ E F : Type*} [Fintype ι] [Fintype κ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [FiniteDimensional ℝ F]

/-- Restricting the possible displacements to a contraction cannot increase
the trace. This applies in particular to an orthogonal projection. -/
theorem weighted_comp_le (A : E →L[ℝ] E) (R : F →L[ℝ] E) (hR : ‖R‖ ≤ 1)
    (q : Law κ) (z : κ → E) :
    weighted (A.comp R) q z ≤ weighted A q z := by
  apply integral_mono (integrable_weighted (A.comp R) q z) (integrable_weighted A q z)
  intro y
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ?_ 2) (pdf_pos _ _ _).le
  rw [liftScore, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_apply]
  refine (R.adjoint.le_opNorm _).trans ?_
  rw [ContinuousLinearMap.adjoint.norm_map]
  exact mul_le_of_le_one_left (norm_nonneg _) hR

section Average

variable {W : Type*} [MeasurableSpace W] (q : W → Law κ) (z : W → κ → E)
    (hq : ∀ i, Measurable fun w => (q w).prob i) (hz : ∀ i, Measurable fun w => z w i)

include hq hz

private theorem varying_pdf :
    Measurable (fun u : W × E => pdf (q u.1) (z u.1) u.2) := by
  unfold Entropy.pdf Score.density
  refine Finset.measurable_sum _ fun i _ => ?_
  have hw : Measurable (fun u : W × E => (q u.1).prob i) := (hq i).comp measurable_fst
  have hm : Measurable (fun u : W × E => z u.1 i) := (hz i).comp measurable_fst
  unfold Score.component weight
  exact (hw.div_const _).mul
    (((measurable_snd.sub hm).norm.pow_const 2).const_mul _).exp

private theorem varying_score :
    Measurable (fun u : W × E => score (q u.1) (z u.1) u.2) := by
  have hp := varying_pdf q z hq hz
  unfold score Score.negScore
  refine Finset.measurable_sum _ fun i _ => ?_
  have hw : Measurable (fun u : W × E => (q u.1).prob i) := (hq i).comp measurable_fst
  have hd : Measurable (fun u : W × E => u.2 - z u.1 i) :=
    measurable_snd.sub ((hz i).comp measurable_fst)
  unfold Score.posterior Score.component weight
  exact (((hw.div_const _).mul ((hd.norm.pow_const 2).const_mul _).exp).div hp).smul
    (hd.const_smul _)

private theorem varying_entropy : Measurable (fun w => entropy (q w) (z w)) := by
  have hp := varying_pdf q z hq hz
  exact ((hp.mul hp.log.neg).stronglyMeasurable.integral_prod_right'
    (ν := volume)).measurable

/-- All component centers, all weights and the displacements may depend
on the label. The law of the independent shift is fixed. -/
theorem varying_info (p : Law ι) (V : W → ι → E)
    (hV : ∀ i, Measurable fun w => V w i) :
    Measurable (fun w => info p (q w) (z w) (V w) 1) := by
  unfold info
  refine (varying_entropy _ _ ?_ ?_).sub (varying_entropy _ _ hq hz)
  · exact fun i => (hq i.2).const_mul _
  · exact fun i => (hz i.2).add ((hV i.1).const_smul _)

theorem measurable_weighted (A : W → F →L[ℝ] E) (hA : Measurable A) :
    Measurable (fun w => weighted (A w) (q w) (z w)) := by
  have hm : Continuous (fun p : (F →L[ℝ] E) × E => ‖p.1.adjoint p.2‖ ^ 2) :=
    ((ContinuousLinearMap.adjoint.continuous.comp continuous_fst).clm_apply
      continuous_snd).norm.pow 2
  have hf := hm.measurable.comp
    ((hA.comp measurable_fst).prodMk (varying_score q z hq hz))
  exact (((varying_pdf q z hq hz).mul hf).stronglyMeasurable.integral_prod_right'
    (ν := volume)).measurable

theorem integrable_conditional_weighted (μ : Measure W) [IsProbabilityMeasure μ]
    (A : W → F →L[ℝ] E) (hA : Measurable A) {P : ℝ} (hP : ∀ᵐ w ∂μ, ‖A w‖ ≤ P) :
    Integrable (fun w => weighted (A w) (q w) (z w)) μ := by
  refine (integrable_const (μ := μ) (P^2 * (Module.finrank ℝ E : ℝ))).mono'
    (measurable_weighted q z hq hz A hA).aestronglyMeasurable ?_
  filter_upwards [hP] with w hw
  rw [Real.norm_of_nonneg (weighted_nonneg _ _ _)]
  exact (weighted_le _ _ _).trans
    (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hw 2) (fisher_le_dim _ _)
      (fisher_nonneg _ _) (sq_nonneg _))

end Average

private theorem unit_info_nonneg (p : Law ι) (q : Law κ) (z : κ → E) (x : ι → E) :
    0 ≤ info p q z x 1 := by
  have h := scaledInfo_nonneg one_pos p q z x
  have hz : units 1 z = z := by funext i; simp [units]
  have hx : units 1 x = x := by funext i; simp [units]
  rwa [scaledInfo_eq one_pos, hz, hx] at h

/-- Average a uniform shift inequality over label-dependent inverse
noise factors. The centers z are expressed in units in which the Gaussian
components have identity covariance. The independent shift R x is in the
original units. -/
theorem weighted_conditional_estimate {W : Type*} [MeasurableSpace W] (μ : Measure W)
    [IsProbabilityMeasure μ] (q : W → Law κ) (z : W → κ → E) (A : W → E →L[ℝ] E)
    (hq : ∀ i, Measurable fun w => (q w).prob i) (hz : ∀ i, Measurable fun w => z w i)
    (hA : Measurable A) {P : ℝ} (hP : ∀ᵐ w ∂μ, ‖A w‖ ≤ P)
    (p : Law ι) (x : ι → F) (R : F →L[ℝ] E) (hR : ‖R‖ ≤ 1) {K : ℕ}
    (h : ∀ L : F →L[ℝ] E, ‖L‖ ≤ P → ∀ (r : Law κ) (u : κ → E),
      2 * info p r u (fun i => L (x i)) 1 ≤
        (1+1/(K:ℝ)^3) * weighted L r u + P ^ (-0.15 : ℝ)) :
    let V := fun w i => A w (R (x i))
    Integrable (fun w => info p (q w) (z w) (V w) 1) μ ∧
    Integrable (fun w => weighted (A w) (q w) (z w)) μ ∧
    2 * (∫ w, info p (q w) (z w) (V w) 1 ∂μ) ≤
      (1+1/(K:ℝ)^3) * (∫ w, weighted (A w) (q w) (z w) ∂μ) + P ^ (-0.15 : ℝ) := by
  intro V
  let c := 1+1/(K:ℝ)^3
  have hc : 0 ≤ c := by unfold c; positivity
  have hb : ∀ᵐ w ∂μ, 2 * info p (q w) (z w) (V w) 1 ≤
      c * weighted (A w) (q w) (z w) + P ^ (-0.15 : ℝ) := by
    filter_upwards [hP] with w hw
    have hL : ‖(A w).comp R‖ ≤ P :=
      ((A w).opNorm_comp_le R).trans ((mul_le_of_le_one_right (norm_nonneg _) hR).trans hw)
    exact (h _ hL (q w) (z w)).trans
      (add_le_add (mul_le_mul_of_nonneg_left (weighted_comp_le _ R hR _ _) hc) le_rfl)
  have hj := integrable_conditional_weighted q z hq hz μ A hA hP
  have hu := (hj.const_mul c).add (integrable_const (μ := μ) (P ^ (-0.15 : ℝ)))
  have hm := varying_info q z hq hz p V (fun i => hA.apply_continuousLinearMap (R (x i)))
  have hi : Integrable (fun w => info p (q w) (z w) (V w) 1) μ := by
    refine hu.mono' hm.aestronglyMeasurable ?_
    filter_upwards [hb] with w hw
    have hn := unit_info_nonneg p (q w) (z w) (V w)
    rw [Real.norm_of_nonneg hn]
    exact (le_mul_of_one_le_left hn (by norm_num : (1:ℝ) ≤ 2)).trans hw
  refine ⟨hi, hj, ?_⟩
  have hu' := integral_mono_ae (hi.const_mul 2) hu hb
  simp only [Pi.add_apply] at hu'
  rw [integral_const_mul, integral_add (hj.const_mul _) (integrable_const _),
    integral_const_mul, integral_const, probReal_univ, one_smul] at hu'
  exact hu'

section Physical

/-- Density in the original coordinates. A maps the component noise to
a standard Gaussian. Both the centers and the argument are in the
original coordinates. -/
def physicalPdf (A : E →L[ℝ] E) (q : Law κ) (z : κ → E) (y : E) :=
  |A.det| * pdf q (A ∘ z) (A y)

/-- Average log likelihood ratio, integrated in the original coordinates. -/
def physicalInfo (A : E →L[ℝ] E) (p : Law ι) (q : Law κ) (z : κ → E) (u : ι → E) :=
  ∫ y, kl p (fun i x => physicalPdf A q z (x - u i)) y

/-- Fisher trace of the noise mixture in the original coordinates. -/
def physicalFisher (A : E →L[ℝ] E) (q : Law κ) (z : κ → E) :=
  ∫ y, physicalPdf A q z y * ‖gradient (fun x => -log (physicalPdf A q z x)) y‖ ^ 2

variable {A : E →L[ℝ] E} (hA : A.det ≠ 0)

include hA

private theorem physical_integral (f : E → ℝ) :
    (∫ y, |A.det| * f (A y)) = ∫ y, f y := by
  let e := (A.toLinearMap.equivOfDetNeZero hA).toContinuousLinearEquiv
  have he : MeasurableEmbedding A := e.toHomeomorph.isClosedEmbedding.measurableEmbedding
  have hm : (volume : Measure E).map A = ENNReal.ofReal |A.det⁻¹| • volume :=
    Measure.map_linearMap_addHaar_eq_smul_addHaar volume (f := A.toLinearMap) hA
  rw [integral_const_mul, ← he.integral_map f, hm, integral_smul_measure,
    ENNReal.toReal_ofReal (abs_nonneg _), smul_eq_mul, abs_inv, mul_inv_cancel_left₀ (abs_ne_zero.mpr hA)]

theorem integral_physicalPdf (q : Law κ) (z : κ → E) :
    (∫ y, physicalPdf A q z y) = 1 :=
  (physical_integral hA (pdf q (A ∘ z))).trans (integral_pdf _ _)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem physicalPdf_pos (q : Law κ) (z : κ → E) (y : E) :
    0 < physicalPdf A q z y :=
  mul_pos (abs_pos.mpr hA) (pdf_pos _ _ _)

omit [MeasurableSpace E] [BorelSpace E] in
/-- The determinant contributes only a constant to the log density.
Differentiating the linear change of coordinates gives the adjoint. -/
theorem physical_gradient (q : Law κ) (z : κ → E) (y : E) :
    gradient (fun x => -log (physicalPdf A q z x)) y =
      liftScore A q (A ∘ z) (A y) := by
  have he : (fun x => -log (physicalPdf A q z x)) =
      (fun x => Entropy.loss q (A ∘ z) (A x) + -log |A.det|) := by
    funext x
    rw [physicalPdf, log_mul (abs_ne_zero.mpr hA) (pdf_pos _ _ _).ne', Entropy.loss]
    ring
  have hw (i : κ) : 0 ≤ weight q E i := by
    simpa [atom, Score.component] using atom_nonneg q (fun _ => (0 : E)) i 0
  have hs : 0 < ∑ i, weight q E i := by
    simpa [Entropy.pdf, Score.density, Score.component] using pdf_pos q (fun _ => (0 : E)) 0
  have h := Score.negLog_hasFDerivAt (v := 1) (A ∘ z) (A y) hw hs
  have hd := (h.comp y A.hasFDerivAt).add_const (-log |A.det|)
  rw [he]
  apply HasGradientAt.gradient
  change HasFDerivAt _ (innerSL ℝ _) _
  convert! hd using 1
  ext u
  exact ContinuousLinearMap.adjoint_inner_left A u (score q (A ∘ z) (A y))

theorem physicalFisher_eq (q : Law κ) (z : κ → E) :
    physicalFisher A q z = weighted A q (A ∘ z) := by
  unfold physicalFisher
  simp_rw [physical_gradient hA, physicalPdf, mul_assoc]
  exact physical_integral hA (fun x => pdf q (A ∘ z) x * ‖liftScore A q (A ∘ z) x‖ ^ 2)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem physical_kl (p : Law ι) (q : Law κ) (z : κ → E) (u : ι → E) (y : E) :
    kl p (fun i x => physicalPdf A q z (x - u i)) y =
      |A.det| * kl p (row q (A ∘ z) (A ∘ u) 1) (A y) := by
  let r := row q (A ∘ z) (A ∘ u) 1
  have he (i : ι) : physicalPdf A q z (y - u i) = |A.det| * r i (A y) := by
    simp only [physicalPdf, r, row, one_smul, map_sub, Function.comp_apply]
  have ha : avg p (fun i x => physicalPdf A q z (x - u i)) y = |A.det| * avg p r (A y) := by
    simp only [avg, he, mul_sum, mul_left_comm (p.prob _)]
  have hp : 0 < avg p r (A y) := by
    rw [show avg p r = _ from avg_eq_pdf p q (A ∘ z) (A ∘ u) 1]
    exact pdf_pos _ _ _
  unfold kl
  rw [ha, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have hi : 0 < r i (A y) := pdf_pos _ _ _
  dsimp only
  rw [he, log_mul (abs_ne_zero.mpr hA) hi.ne', log_mul (abs_ne_zero.mpr hA) hp.ne']
  unfold r
  ring

theorem physicalInfo_eq (p : Law ι) (q : Law κ) (z : κ → E) (u : ι → E) :
    physicalInfo A p q z u = info p q (A ∘ z) (A ∘ u) 1 := by
  unfold physicalInfo
  simp_rw [physical_kl hA]
  rw [physical_integral hA (kl p (row q (A ∘ z) (A ∘ u) 1))]
  exact (kl_integral _ _ _ _ _ (avg_eq_pdf _ _ _ _ _)).2

end Physical

section Covariance

omit [MeasurableSpace E] [BorelSpace E] in
/-- Inversion on the group of invertible noise factors, extended by zero
to all linear maps. The extension lets us ignore exceptional labels. -/
theorem measurable_inverse_factor :
    Measurable (Ring.inverse : (E →L[ℝ] E) → E →L[ℝ] E) := by
  let S := {M : E →L[ℝ] E | IsUnit M}
  have hm : MeasurableSet S := Units.isOpen.measurableSet
  have hc : ContinuousOn Ring.inverse S := by
    rintro _ ⟨M, rfl⟩
    exact (NormedRing.inverse_continuousAt M).continuousWithinAt
  have he : Ring.inverse = S.piecewise Ring.inverse (fun _ => (0 : E →L[ℝ] E)) := by
    funext M
    by_cases h : M ∈ S
    · simp only [Set.piecewise, ite_eq_left h]
    simp only [Set.piecewise, ite_eq_right h]
    exact Ring.inverse_non_unit M h
  rw [he]
  exact hc.measurable_piecewise continuous_const.continuousOn hm

omit [MeasurableSpace E] [BorelSpace E] in
/-- For noise M G with G standard Gaussian, the variance in direction y
is the squared norm of M† y. A covariance floor of P⁻² forces the
whitening map to exist and bounds its operator norm by P. -/
theorem whitening_of_covariance {M : E →L[ℝ] E} {P : ℝ} (hP : 0 < P)
    (hcov : ∀ y, ‖y‖ ^ 2 / P ^ 2 ≤ ‖M.adjoint y‖ ^ 2) :
    IsUnit M ∧ (Ring.inverse M).det ≠ 0 ∧ ‖Ring.inverse M‖ ≤ P := by
  have hn (y : E) : ‖y‖ ≤ P * ‖M.adjoint y‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [mul_pow]
    exact (div_le_iff₀' (by positivity : 0 < P ^ 2)).mp (hcov y)
  have hi : Function.Injective M.adjoint := by
    intro x y he
    have h := hn (x - y)
    rw [map_sub, he, sub_self, norm_zero, mul_zero] at h
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm h (norm_nonneg _)))
  have hu : IsUnit M := by
    rw [← isUnit_star, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.isUnit_iff_bijective]
    exact ⟨hi, LinearMap.surjective_of_injective (f := M.adjoint.toLinearMap) hi⟩
  have hu' : IsUnit (Ring.inverse M) := by
    rw [Ring.inverse_of_isUnit hu]
    exact Units.isUnit _
  have hd : (Ring.inverse M).det ≠ 0 := by
    exact isUnit_iff_ne_zero.mp (LinearMap.isUnit_det _
      (ContinuousLinearMap.isUnit_iff_isUnit_toLinearMap.mp hu'))
  refine ⟨hu, hd, ?_⟩
  have hm : (Ring.inverse M).comp M = ContinuousLinearMap.id ℝ E :=
    Ring.inverse_mul_cancel M hu
  rw [← ContinuousLinearMap.adjoint.norm_map (Ring.inverse M)]
  apply ContinuousLinearMap.opNorm_le_bound _ hP.le
  intro x
  have he := hn ((Ring.inverse M).adjoint x)
  rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_comp, hm,
    ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply] at he
  exact he

open ProbabilityTheory

/-- The covariance bound above is a bound on the actual directional
variance of the linear image of standard Gaussian noise. -/
theorem component_variance (M : E →L[ℝ] E) (x : E) :
    ProbabilityTheory.variance (fun g => ⟪x, M g⟫) (stdGaussian E) = ‖M.adjoint x‖ ^ 2 := by
  have he : (fun g => ⟪x, M g⟫) = (innerSL ℝ (M.adjoint x) : E → ℝ) := by
    funext g
    exact (ContinuousLinearMap.adjoint_inner_left M g x).symm
  rw [he, variance_dual_stdGaussian, innerSL_apply_norm]

private theorem physical_map {A M : E →L[ℝ] E} (hd : A.det ≠ 0)
    (hi : ∀ x, M (A x) = x) (q : Law κ) (z : κ → E) :
    Empirical.output volume (physicalPdf A q z) =
      (InformationDerivative.output q (A ∘ z)).map M := by
  have hp : IsProbabilityMeasure (Empirical.output volume (physicalPdf A q z)) :=
    Empirical.output_probability (fun y => (physicalPdf_pos hd q z y).le)
      (integral_physicalPdf hd q z)
  have hq := InformationDerivative.output_probability q (A ∘ z)
  have hm : Measurable (physicalPdf A q z) := by
    have hc : Continuous (pdf q (A ∘ z)) := by
      change Continuous (fun y => ∑ i, atom q (A ∘ z) i y)
      exact continuous_finsetSum _ fun i _ => by unfold atom Score.component; fun_prop
    exact (hc.comp A.continuous).measurable.const_mul _
  ext s hs
  rw [Measure.map_apply M.measurable hs, ← measureReal_eq_measureReal_iff
    (measure_ne_top _ _) (measure_ne_top _ _), ← integral_indicator_one hs,
    ← integral_indicator_one (hs.preimage M.measurable), InformationDerivative.integral_output,
    Empirical.output, integral_withDensity_eq_integral_toReal_smul hm.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (physicalPdf_pos hd q z _).le, smul_eq_mul]
  refine Eq.trans ?_ (physical_integral hd
    (fun x => pdf q (A ∘ z) x * (M ⁻¹' s).indicator 1 x))
  apply integral_congr_ae
  filter_upwards with y
  simp only [physicalPdf, Set.indicator, Set.mem_preimage, hi, Pi.one_apply, mul_assoc]

/-- Every measurable event has the probability obtained by drawing a
component with law q and adding its center to M G. The same factor M
is used in all components, with no restriction on the centers. -/
theorem physical_law {M : E →L[ℝ] E} {P : ℝ} (hP : 0 < P)
    (hcov : ∀ y, ‖y‖ ^ 2 / P ^ 2 ≤ ‖M.adjoint y‖ ^ 2)
    (q : Law κ) (z : κ → E) {s : Set E} (hs : MeasurableSet s) :
    Empirical.output volume (physicalPdf (Ring.inverse M) q z) s =
      ∑ i, ENNReal.ofReal (q.prob i) * stdGaussian E ((fun g => z i + M g) ⁻¹' s) := by
  obtain ⟨hu, hd, _⟩ := whitening_of_covariance hP hcov
  have hi (x : E) : M (Ring.inverse M x) = x :=
    congrArg (fun L : E →L[ℝ] E => L x) (Ring.mul_inverse_cancel M hu)
  rw [physical_map hd hi, Measure.map_apply M.measurable hs,
    GaussianBlock.output_apply _ _ (hs.preimage M.measurable)]
  simp only [Set.preimage, Set.mem_ofPred_eq, Function.comp_apply, map_add, hi]

end Covariance

open Comparison ClippedChannel

section Applications

variable [MeasurableSpace F] [BorelSpace F]
    {T Ω : Type*} [MeasurableSpace Ω]
    {l : Filter T} {a b : ℝ} {K : ℕ}
    (D : T → State F Ω K a b)
    (hK : 4194304 ≤ K) (hd : 128*Module.finrank ℝ F ≤ K)
    (hg : 1/4 ≤ a^2) (ha : a^2 < 1) (hb : b^2 < 1)
    (hn : Tendsto (fun t => ((D t).n:ℝ)) l atTop)
    {σ : T → ℝ} (hs : ∀ t, |σ t| = 1)
    {α : T → Type*} [∀ t, Fintype (α t)] [∀ t, MeasurableSpace (α t)]
    [∀ t, MeasurableSingletonClass (α t)]
    (I : ∀ t, Ω → α t) (B : ∀ t, α t → F)
    (mI : ∀ t, Measurable (I t))
    (hB : ∀ t, ∀ᵐ ω ∂(D t).law, (D t).B ω = B t (I t ω))

include hK hd hg ha hb hn hs mI hB

/-- The same threshold works for every contraction, all finite mixtures
and every measurable choice of whitening map of norm at most P. -/
theorem weighted_conditional_from_outputs :
    ∀ᶠ t in l, ∀ (R : F →L[ℝ] E), ‖R‖ ≤ 1 →
      ∀ (W β : Type*) [MeasurableSpace W] [Fintype β]
        (μ : Measure W) [IsProbabilityMeasure μ] (q : W → Law β) (z : W → β → E)
        (A : W → E →L[ℝ] E),
        (∀ i, Measurable fun w => (q w).prob i) → (∀ i, Measurable fun w => z w i) →
        Measurable A → (∀ᵐ w ∂μ, ‖A w‖ ≤ P K (D t).n) →
        let p : Law (α t) := ⟨fun i => ((D t).law.map (I t)).real {i},
          fun _ => measureReal_nonneg,by simp⟩
        let u := fun i => R ((σ t / √(Q K (D t).n)) • B t i)
        Integrable (fun w => info p (q w) (z w) (A w ∘ u) 1) μ ∧
        Integrable (fun w => weighted (A w) (q w) (z w)) μ ∧
        2 * (∫ w, info p (q w) (z w) (A w ∘ u) 1 ∂μ) ≤
          (1+1/(K:ℝ)^3) * (∫ w, weighted (A w) (q w) (z w) ∂μ) +
            P K (D t).n ^ (-0.15 : ℝ) := by
  have hh := weighted_from_outputs (E := E) D hK hd hg ha hb hn hs I B mI hB
  filter_upwards [hh] with t ht
  intro R hR W β _ _ μ _ q z A hq hz hA hP p u
  exact weighted_conditional_estimate μ q z A hq hz hA hP p
    (fun i => (σ t / √(Q K (D t).n)) • B t i) R hR (K := K) (fun L hL => ht L hL β)


/-- Original coordinates throughout, including the centers and the
gradient in the Fisher trace. Both the determinant and the additive
term it contributes to log density cancel from the likelihood ratio. -/
theorem physical_conditional_from_outputs :
    ∀ᶠ t in l, ∀ (R : F →L[ℝ] E), ‖R‖ ≤ 1 →
      ∀ (W β : Type*) [MeasurableSpace W] [Fintype β]
        (μ : Measure W) [IsProbabilityMeasure μ] (q : W → Law β) (z : W → β → E)
        (A : W → E →L[ℝ] E),
        (∀ i, Measurable fun w => (q w).prob i) → (∀ i, Measurable fun w => z w i) →
        Measurable A → (∀ᵐ w ∂μ, (A w).det ≠ 0 ∧ ‖A w‖ ≤ P K (D t).n) →
        let p : Law (α t) := ⟨fun i => ((D t).law.map (I t)).real {i},
          fun _ => measureReal_nonneg,by simp⟩
        let u := fun i => R ((σ t / √(Q K (D t).n)) • B t i)
        Integrable (fun w => physicalInfo (A w) p (q w) (z w) u) μ ∧
        Integrable (fun w => physicalFisher (A w) (q w) (z w)) μ ∧
        2 * (∫ w, physicalInfo (A w) p (q w) (z w) u ∂μ) ≤
          (1+1/(K:ℝ)^3) * (∫ w, physicalFisher (A w) (q w) (z w) ∂μ) +
            P K (D t).n ^ (-0.15 : ℝ) := by
  have hh := weighted_conditional_from_outputs (E := E) D hK hd hg ha hb hn hs I B mI hB
  filter_upwards [hh] with t ht
  intro R hR W β _ _ μ _ q z A hq hz hA hP p u
  let Z := fun w => A w ∘ z w
  have hZ (i : β) : Measurable (fun w => Z w i) := by
    have hc : Continuous (fun p : (E →L[ℝ] E) × E => p.1 p.2) :=
      continuous_fst.clm_apply continuous_snd
    exact hc.measurable.comp (hA.prodMk (hz i))
  obtain ⟨hi, hj, hb'⟩ := ht R hR W β μ q Z A hq hZ hA (hP.mono fun _ hw => hw.2)
  have he : (fun w => physicalInfo (A w) p (q w) (z w) u) =ᵐ[μ]
      fun w => info p (q w) (Z w) (A w ∘ u) 1 :=
    hP.mono fun w hw => physicalInfo_eq hw.1 p (q w) (z w) u
  have hf : (fun w => physicalFisher (A w) (q w) (z w)) =ᵐ[μ]
      fun w => weighted (A w) (q w) (Z w) :=
    hP.mono fun w hw => physicalFisher_eq hw.1 (q w) (z w)
  refine ⟨hi.congr he.symm, hj.congr hf.symm, ?_⟩
  rw [integral_congr_ae he, integral_congr_ae hf]
  exact hb'

/-- Conditional shift estimate for a finite mixture with component noise
M(w) G. The sole size condition on the noise is the lower bound P⁻² on
its variance in every unit direction, almost surely in the label. -/
theorem covariance_from_outputs :
    ∀ᶠ t in l, ∀ (R : F →L[ℝ] E), ‖R‖ ≤ 1 →
      ∀ (W β : Type*) [MeasurableSpace W] [Fintype β]
        (μ : Measure W) [IsProbabilityMeasure μ] (q : W → Law β) (z : W → β → E)
        (M : W → E →L[ℝ] E),
        (∀ i, Measurable fun w => (q w).prob i) → (∀ i, Measurable fun w => z w i) →
        Measurable M →
        (∀ᵐ w ∂μ, ∀ y, ‖y‖ ^ 2 / (P K (D t).n) ^ 2 ≤ ‖(M w).adjoint y‖ ^ 2) →
        let A := fun w => Ring.inverse (M w)
        let p : Law (α t) := ⟨fun i => ((D t).law.map (I t)).real {i},
          fun _ => measureReal_nonneg,by simp⟩
        let u := fun i => R ((σ t / √(Q K (D t).n)) • B t i)
        Integrable (fun w => physicalInfo (A w) p (q w) (z w) u) μ ∧
        Integrable (fun w => physicalFisher (A w) (q w) (z w)) μ ∧
        2 * (∫ w, physicalInfo (A w) p (q w) (z w) u ∂μ) ≤
          (1+1/(K:ℝ)^3) * (∫ w, physicalFisher (A w) (q w) (z w) ∂μ) +
            P K (D t).n ^ (-0.15 : ℝ) := by
  have hh := physical_conditional_from_outputs (E := E) D hK hd hg ha hb hn hs I B mI hB
  filter_upwards [hh] with t ht
  intro R hR W β _ _ μ _ q z M hq hz hM hcov A
  have hn' : 0 < (D t).n := by have := (D t).hn; omega
  have hP : 0 < P K (D t).n := by unfold P; positivity
  exact ht R hR W β μ q z A hq hz (measurable_inverse_factor.comp hM)
    (hcov.mono fun _ hw => (whitening_of_covariance hP hw).2)

end Applications

end Letters.ShiftLaw
