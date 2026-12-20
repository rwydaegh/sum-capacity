import Six.RealFlowBasic
import Six.EntranceRealDensity
import Six.EntranceRealCross

/-! A quadratic upper support for the entropy as a function of its centers.
All expectations use the original input and a single independent Gaussian. -/

noncomputable section
namespace Six.EntranceReal.RealFlow

open MeasureTheory ProbabilityTheory Real Mixture Letters
open scoped RealInnerProductSpace

variable {E Ω : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

local notation "γ" => stdGaussian E
local notation "C" => (GaussianList.mass E 1)⁻¹

variable {X Y V : Ω → E}

theorem output_lp (hi : MemLp X 2 μ) :
    MemLp (fun w : Ω × E => X w.1 + w.2) 2 (μ.prod γ) :=
  (hi.comp_measurePreserving measurePreserving_fst).add
    ((IsGaussian.memLp_two_id (μ := γ)).comp_measurePreserving measurePreserving_snd)

theorem loss_int (hm : Measurable X) (hi : MemLp X 2 μ) :
    Integrable (fun w : Ω × E => -log (density (μ.map X) (X w.1 + w.2))) (μ.prod γ) := by
  have : IsProbabilityMeasure (μ.map X) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  have hf : Measurable (fun w : Ω × E => -log (density (μ.map X) (X w.1+w.2))) :=
    ((density_measurable (μ.map X)).comp
    ((hm.comp measurable_fst).add measurable_snd)).log.neg
  refine ((integrable_const (2 * (-log (density (μ.map X) 0)))).add
    (output_lp μ hi).norm.integrable_sq).mono' hf.aestronglyMeasurable ?_
  refine ae_of_all _ fun w => ?_
  rw [Real.norm_of_nonneg (loss_nonneg _ _)]
  exact loss_upper _ _

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem normalizer : 0 < C := by unfold GaussianList.mass; positivity

private theorem full_int (hm : Measurable X) (hi : MemLp X 2 μ) :
    Integrable (fun w : Ω × E => -log (C * density (μ.map X) (X w.1 + w.2))) (μ.prod γ) := by
  have : IsProbabilityMeasure (μ.map X) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  simp_rw [log_mul (normalizer (E := E)).ne' (positive (μ.map X) _).ne',neg_add]
  exact (integrable_const _).add (loss_int μ hm hi)

private theorem full_eq (hm : Measurable X) (hi : MemLp X 2 μ) :
    (∫ w : Ω × E, -log (C * density (μ.map X) (X w.1 + w.2)) ∂μ.prod γ) =
      -log C + entropy μ X := by
  have : IsProbabilityMeasure (μ.map X) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  simp_rw [log_mul (normalizer (E := E)).ne' (positive (μ.map X) _).ne',neg_add]
  rw [entropy,integral_add (integrable_const _) (loss_int μ hm hi),integral_const,probReal_univ,one_smul]

/-- Apply the entropy comparison with a common input and the same noise.
The real parameter t may have either sign. -/
theorem entropy_support (hm : Measurable X) (hi : MemLp X 2 μ)
    (hn : Measurable Y) (hj : MemLp Y 2 μ) (hv : MemLp V 2 μ)
    (t : ℝ) (he : ∀ w, Y w = X w + t • V w) :
    entropy μ Y ≤ entropy μ X + t * pairing μ X V + t^2 / 2 * ∫ w, ‖V w‖^2 ∂μ := by
  have : IsProbabilityMeasure (μ.map X) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (μ.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hn.aemeasurable).mpr inferInstance
  have hc := normalizer (E := E)
  have hp : Integrable (fun w : Ω × E => ⟪score (μ.map X) (X w.1+w.2),V w.1⟫)
      (μ.prod γ) := Heat.pair_int (score_lp μ X hm) (hv.comp_fst γ)
  have hs : Integrable (fun w : Ω × E => ‖V w.1‖^2) (μ.prod γ) :=
    (hv.comp_measurePreserving measurePreserving_fst).norm.integrable_sq
  have hd := (hp.const_mul t).fun_add (hs.const_mul (t^2/2))
  have hh := entropy_compare (f := fun y => C * density (μ.map Y) y)
    (g := fun y => C * density (μ.map X) y)
    (measurable_const.mul (density_measurable (μ.map Y)))
    (fun y => mul_pos hc (positive (μ.map Y) y)) (mixture_law μ Y hn)
    (measurable_const.mul (density_measurable (μ.map X)))
    (fun y => mul_pos hc (positive (μ.map X) y)) (mixture_law μ X hm)
    (full_int μ hn hj) (full_int μ hm hi) hd
  have hh' := hh (ae_of_all _ fun w => by
    rw [log_mul hc.ne' (positive (μ.map X) _).ne',log_mul hc.ne' (positive (μ.map X) _).ne',he,
      add_right_comm (X w.1)]
    have hu := tangent (μ.map X) (X w.1+w.2) (t • V w.1)
    rw [real_inner_smul_right,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs] at hu
    linarith only [hu])
  have heq : (∫ w : Ω × E, ‖V w.1‖^2 ∂μ.prod γ) = ∫ w, ‖V w‖^2 ∂μ :=
    measurePreserving_fst.hasLaw.integral_comp hv.norm.integrable_sq.aestronglyMeasurable
  rw [full_eq μ hn hj,full_eq μ hm hi,integral_add (hp.const_mul t) (hs.const_mul _),
    integral_const_mul, integral_const_mul,heq] at hh'
  unfold pairing
  linarith only [hh']

end Six.EntranceReal.RealFlow

/-! Differentiability of the entropy of an arbitrary square-integrable
input observed by a linear map in standard Gaussian noise. We use both
directions of the entropy support estimate. Only first derivatives of
the maps at the specified time are needed. -/

noncomputable section
namespace Six.EntranceReal.RealFlow

open MeasureTheory ProbabilityTheory Filter Real Mixture
open scoped RealInnerProductSpace Topology

variable {E Ω W : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [MeasurableSpace W] [BorelSpace W]
    {U : Ω → W} {α : Type*} {l : Filter α} [l.IsCountablyGenerated]
    {A B : α → W →L[ℝ] E} {A₀ B₀ : W →L[ℝ] E}

local notation "γ" => stdGaussian E

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace W] [BorelSpace W] [l.IsCountablyGenerated] in
private theorem eval_tendsto (ha : Tendsto A l (𝓝 A₀)) (w : W) :
    Tendsto (fun t => A t w) l (𝓝 (A₀ w)) :=
  ((ContinuousLinearMap.apply ℝ E w).continuous.tendsto A₀).comp ha

theorem pairing_tendsto (hm : Measurable U) (hi : MemLp U 2 μ)
    (ha : Tendsto A l (𝓝 A₀)) (hb : Tendsto B l (𝓝 B₀)) :
    Tendsto (fun t => pairing μ (A t ∘ U) (B t ∘ U)) l
      (𝓝 (pairing μ (A₀ ∘ U) (B₀ ∘ U))) := by
  let X (t : α) := A t ∘ U
  let Y := A₀ ∘ U
  have hx (t : α) : Measurable (X t) := (A t).continuous.measurable.comp hm
  have hy : Measurable Y := A₀.continuous.measurable.comp hm
  have : IsProbabilityMeasure (μ.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hy.aemeasurable).mpr inferInstance
  have hc (w : Ω) : Tendsto (fun t => X t w) l (𝓝 (Y w)) := eval_tendsto ha (U w)
  have hd := ((density_tendsto μ hx hy hc (tendsto_const_nhds (x := (0 : E)))).log
    (positive (μ.map Y) 0).ne').neg
  let L := -log (density (μ.map Y) 0)
  let M (w : Ω × E) := 2 * (L+2 + ((‖A₀‖+1) * ‖U w.1‖ + ‖w.2‖))
  let N (w : Ω × E) := (‖B₀‖+1) * ‖U w.1‖
  have hU : MemLp (fun w : Ω × E => ‖U w.1‖) 2 (μ.prod γ) := hi.norm.comp_fst γ
  have hz : MemLp (fun w : Ω × E => ‖w.2‖) 2 (μ.prod γ) :=
    (IsGaussian.memLp_two_id (μ := γ)).norm.comp_snd μ
  have hM : MemLp M 2 (μ.prod γ) :=
    ((memLp_const (L+2)).add ((hU.const_mul (‖A₀‖+1)).add hz)).const_mul 2
  have hN : MemLp N 2 (μ.prod γ) := hU.const_mul _
  unfold pairing
  refine tendsto_integral_filter_of_dominated_convergence (fun w => M w * N w)
    (Eventually.of_forall fun t => ?_) ?_ (hM.integrable_mul hN) (ae_of_all _ fun w => ?_)
  · have : IsProbabilityMeasure (μ.map (X t)) :=
      (Measure.isProbabilityMeasure_map_iff (hx t).aemeasurable).mpr inferInstance
    exact (((score_measurable (μ.map (X t))).comp
      (((hx t).comp measurable_fst).add measurable_snd)).inner
      (((B t).continuous.measurable.comp hm).comp measurable_fst)).aestronglyMeasurable
  · filter_upwards [hd.eventually (gt_mem_nhds (lt_add_one _)),
      ha.norm.eventually (gt_mem_nhds (lt_add_one _)),hb.norm.eventually
        (gt_mem_nhds (lt_add_one _))] with t ht htA htB
    have : IsProbabilityMeasure (μ.map (X t)) :=
      (Measure.isProbabilityMeasure_map_iff (hx t).aemeasurable).mpr inferInstance
    refine ae_of_all _ fun w => (norm_inner_le_norm _ _).trans ?_
    have h₁ : ‖X t w.1‖ ≤ (‖A₀‖+1) * ‖U w.1‖ :=
      ((A t).le_opNorm _).trans (mul_le_mul_of_nonneg_right htA.le (norm_nonneg _))
    have h₂ : ‖score (μ.map (X t)) (X t w.1+w.2)‖ ≤ M w := by
      refine (score_bound _ _).trans ?_
      unfold M L
      linarith only [ht,h₁,norm_add_le (X t w.1) w.2]
    exact mul_le_mul h₂ (((B t).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right htB.le (norm_nonneg _))) (norm_nonneg _)
      ((norm_nonneg _).trans h₂)
  · exact (score_tendsto μ hx hy hc ((hc w.1).add tendsto_const_nhds)).inner
      (eval_tendsto hb (U w.1))

omit [MeasurableSpace W] [BorelSpace W] [MeasurableSpace E] [BorelSpace E]
    [FiniteDimensional ℝ E] [IsProbabilityMeasure μ] in
private theorem energy_tendsto (hi : MemLp U 2 μ) (hb : Tendsto B l (𝓝 B₀)) :
    Tendsto (fun t => ∫ w, ‖B t (U w)‖^2 ∂μ) l (𝓝 (∫ w, ‖B₀ (U w)‖^2 ∂μ)) := by
  refine tendsto_integral_filter_of_dominated_convergence
    (fun w => ((‖B₀‖+1) * ‖U w‖)^2)
    (Eventually.of_forall fun t => (hi.continuousLinearMap_comp
      (B t)).norm.integrable_sq.aestronglyMeasurable) ?_
    (hi.norm.const_mul _).integrable_sq (ae_of_all _ fun w => (eval_tendsto hb (U w)).norm.pow 2)
  filter_upwards [hb.norm.eventually (gt_mem_nhds (lt_add_one _))] with t ht
  refine ae_of_all _ fun w => ?_
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (((B t).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right ht.le (norm_nonneg _))) 2

private theorem quotient_bounds {x y t a b d : ℝ} (ht : t ≠ 0)
    (hu : y ≤ x + t*a + t^2/2*d) (hl : x ≤ y + (-t)*b + (-t)^2/2*d) :
    min (a + t/2*d) (b - t/2*d) ≤ t⁻¹ * (y-x) ∧
    t⁻¹ * (y-x) ≤ max (a + t/2*d) (b - t/2*d) := by
  rw [← div_eq_inv_mul]
  rcases ht.lt_or_gt with ht|ht
  · exact ⟨(min_le_left _ _).trans ((le_div_iff_of_neg ht).mpr (by linarith only [hu])),
      ((div_le_iff_of_neg ht).mpr (by linarith only [hl])).trans (le_max_right _ _)⟩
  · exact ⟨(min_le_right _ _).trans ((le_div_iff₀ ht).mpr (by linarith only [hl])),
      ((div_le_iff₀ ht).mpr (by linarith only [hu])).trans (le_max_left _ _)⟩

/-- The input may be continuous. The observing map is differentiable at
a single time and the fixed input has finite second moment. -/
theorem entropy_path (hm : Measurable U) (hi : MemLp U 2 μ)
    {F : ℝ → W →L[ℝ] E} {D : W →L[ℝ] E} {u : ℝ} (hf : HasDerivAt F D u) :
    HasDerivAt (fun t => entropy μ (F t ∘ U)) (pairing μ (F u ∘ U) (D ∘ U)) u := by
  let B (t : ℝ) := t⁻¹ • (F (u+t) - F u)
  let d (t : ℝ) := ∫ w, ‖B t (U w)‖^2 ∂μ
  let a (t : ℝ) := pairing μ (F u ∘ U) (B t ∘ U) + t/2*d t
  let b (t : ℝ) := pairing μ (F (u+t) ∘ U) (B t ∘ U) - t/2*d t
  let v := pairing μ (F u ∘ U) (D ∘ U)
  have hb : Tendsto B (𝓝[≠] 0) (𝓝 D) := hf.tendsto_slope_zero
  have ht : Tendsto (fun t : ℝ => t) (𝓝[≠] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hu : Tendsto (fun t : ℝ => u + t) (𝓝[≠] 0) (𝓝 u) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := u)).add ht
  have he : Tendsto (fun t => t/2*d t) (𝓝[≠] 0) (𝓝 0) := by
    simpa only [zero_div,zero_mul] using (ht.div_const 2).mul (energy_tendsto μ hi hb)
  have ha : Tendsto a (𝓝[≠] 0) (𝓝 v) := by
    simpa only [add_zero] using
      (pairing_tendsto μ hm hi (tendsto_const_nhds (x := F u)) hb).add he
  have hc : Tendsto b (𝓝[≠] 0) (𝓝 v) := by
    simpa only [sub_zero,Function.comp_apply,b,v] using (pairing_tendsto μ hm hi (hf.continuousAt.tendsto.comp hu) hb).sub he
  have hd : ∀ᶠ t : ℝ in 𝓝[≠] 0,
      min (a t) (b t) ≤ t⁻¹ * (entropy μ (F (u+t) ∘ U) - entropy μ (F u ∘ U)) ∧
      t⁻¹ * (entropy μ (F (u+t) ∘ U) - entropy μ (F u ∘ U)) ≤ max (a t) (b t) := by
    filter_upwards [self_mem_nhdsWithin] with t hne
    have hn : t ≠ 0 := hne
    have hx (w : Ω) : F (u+t) (U w) = F u (U w) + t • B t (U w) := by
      change _ = F u (U w) + t • t⁻¹ • (F (u+t) (U w) - F u (U w))
      rw [smul_inv_smul₀ hn]
      abel
    have hy (w : Ω) : F u (U w) = F (u+t) (U w) + (-t) • B t (U w) := by
      rw [neg_smul,hx]
      abel
    have m (r : ℝ) : Measurable (F r ∘ U) := (F r).continuous.measurable.comp hm
    have i (r : ℝ) := hi.continuousLinearMap_comp (F r)
    have j := hi.continuousLinearMap_comp (B t)
    exact quotient_bounds hn (entropy_support μ (m u) (i u) (m (u+t)) (i (u+t)) j t hx)
      (entropy_support μ (m (u+t)) (i (u+t)) (m u) (i u) j (-t) hy)
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hl := ha.min hc
  have hh := ha.max hc
  rw [min_self] at hl
  rw [max_self] at hh
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hh
    (hd.mono fun _ h => h.1) (hd.mono fun _ h => h.2)

end Six.EntranceReal.RealFlow
