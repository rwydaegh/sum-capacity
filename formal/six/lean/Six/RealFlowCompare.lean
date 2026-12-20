import Six.RealFlowPath
import Six.RealStopVolume

/-! The entropy tangent on a coupling of two observations with different
diagonal variances. We compute both densities against the same physical
Lebesgue measure. The two hidden variables can have different laws. -/

noncomputable section
namespace Six.EntranceReal.RealFlow

open MeasureTheory ProbabilityTheory Finset Real Letters Mixture
open HeatBlocks (rootMap inverseRoot inv_rootMap)
open scoped RealInnerProductSpace ENNReal

variable {E Ω Ω' Ξ κ : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fintype κ] (e : OrthonormalBasis κ ℝ E) (S : κ → ℝ)

private theorem det_positive (hs : ∀ j, 0 < S j) : 0 < ∏ j, √(S j) :=
  prod_pos fun j _ => sqrt_pos.mpr (hs j)

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace Ξ]

local notation "γ" => stdGaussian E
local notation "C" => (GaussianList.mass E 1)⁻¹

private theorem rescale_law (hs : ∀ j, 0 < S j) (g : E → ℝ) (hg : Measurable g) :
    HasLaw (rootMap e S)
      (volume.withDensity (fun y => ENNReal.ofReal ((∏ j, √(S j))⁻¹ * g (inverseRoot e S y))))
      (volume.withDensity (fun y => ENNReal.ofReal (g y))) :=
  ⟨(rootMap e S).continuous.aemeasurable, Stop.map_volume_density e S hs hg⟩

variable (μ : Measure Ω) [IsProbabilityMeasure μ] {X : Ω → E}

def output (X : Ω → E) (w : Ω × E) := X w.1 + rootMap e S w.2

def pdf (X : Ω → E) (y : E) :=
  (∏ j, √(S j))⁻¹ * (C * density (μ.map (inverseRoot e S ∘ X)) (inverseRoot e S y))

private theorem pdf_meas (hx : Measurable X) : Measurable (pdf e S μ X) := by
  have : IsProbabilityMeasure (μ.map (inverseRoot e S ∘ X)) :=
    (Measure.isProbabilityMeasure_map_iff ((inverseRoot e S).continuous.measurable.comp hx).aemeasurable).mpr
      inferInstance
  exact measurable_const.mul (measurable_const.mul
    ((density_measurable _).comp (inverseRoot e S).continuous.measurable))

private theorem pdf_pos (hx : Measurable X) (hs : ∀ j, 0 < S j) (y : E) :
    0 < pdf e S μ X y := by
  have : IsProbabilityMeasure (μ.map (inverseRoot e S ∘ X)) :=
    (Measure.isProbabilityMeasure_map_iff ((inverseRoot e S).continuous.measurable.comp hx).aemeasurable).mpr
      inferInstance
  exact mul_pos (inv_pos.mpr (det_positive S hs)) (mul_pos
    (by unfold GaussianList.mass; positivity) (positive _ _))

theorem output_law (hx : Measurable X) (hs : ∀ j, 0 < S j) :
    HasLaw (output e S X) (volume.withDensity (fun y => ENNReal.ofReal (pdf e S μ X y)))
      (μ.prod γ) := by
  have hm := (inverseRoot e S).continuous.measurable.comp hx
  have : IsProbabilityMeasure (μ.map (inverseRoot e S ∘ X)) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  have hh := rescale_law e S hs (fun y => C * density (μ.map (inverseRoot e S ∘ X)) y)
    (measurable_const.mul (density_measurable _))
  refine (hh.comp (mixture_law μ _ hm)).congr (ae_of_all _ fun w => ?_)
  simp only [output,Function.comp_apply,map_add,HeatBlocks.rootMap_inv e S hs]

theorem output_mem (hi : MemLp X 2 μ) : MemLp (output e S X) 2 (μ.prod γ) :=
  (hi.comp_fst γ).add (((IsGaussian.memLp_two_id (μ := γ)).comp_snd μ).continuousLinearMap_comp
    (rootMap e S))

private theorem output_loss (hx : Measurable X) (hi : MemLp X 2 μ) (hs : ∀ j, 0 < S j) :
    Integrable (fun w => -log (pdf e S μ X (output e S X w))) (μ.prod γ) ∧
    2 * (∫ w, -log (pdf e S μ X (output e S X w)) ∂μ.prod γ) =
      H e μ X S - 2*log C := by
  have hm := (inverseRoot e S).continuous.measurable.comp hx
  have : IsProbabilityMeasure (μ.map (inverseRoot e S ∘ X)) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  have hc : 0 < C := by unfold GaussianList.mass; positivity
  have he (w : Ω × E) : -log (pdf e S μ X (output e S X w)) =
      (log (∏ j, √(S j)) - log C) +
      -log (density (μ.map (inverseRoot e S ∘ X)) ((inverseRoot e S ∘ X) w.1+w.2)) := by
    rw [pdf,output,map_add,inv_rootMap e S hs,log_mul (inv_pos.mpr (det_positive S hs)).ne'
      (mul_pos hc (positive _ _)).ne',log_mul hc.ne' (positive _ _).ne',log_inv,
      Function.comp_apply]
    ring
  have hl := loss_int μ hm (hi.continuousLinearMap_comp (inverseRoot e S))
  simp_rw [he]
  refine ⟨(integrable_const _).add hl,?_⟩
  rw [integral_add (integrable_const _) hl,integral_const,probReal_univ,one_smul,
    log_prod (fun j _ => (sqrt_pos.mpr (hs j)).ne'),H,entropy]
  simp_rw [fun j => log_sqrt (hs j).le]
  rw [← sum_div]
  ring

variable {ν : Measure Ξ} {p : Ξ → Ω × E}

private theorem pulled_loss (hp : HasLaw p (μ.prod (stdGaussian E)) ν)
    (hx : Measurable X) (hi : MemLp X 2 μ) (hs : ∀ j, 0 < S j) :
    Integrable (fun w => -log (pdf e S μ X (output e S X (p w)))) ν ∧
    2 * (∫ w, -log (pdf e S μ X (output e S X (p w))) ∂ν) =
      H e μ X S - 2*log C := by
  obtain ⟨hl,he⟩ := output_loss e S μ hx hi hs
  exact ⟨hp.integrable_comp hl, (congrArg (fun x : ℝ => 2 * x) (hp.integral_comp hl.aestronglyMeasurable)).trans he⟩

variable (T : κ → ℝ) (ρ : Measure Ω') [IsProbabilityMeasure ρ]
    {Y : Ω' → E} {q : Ξ → Ω' × E}

set_option maxHeartbeats 850000 in
theorem H_compare (hp : HasLaw p (μ.prod (stdGaussian E)) ν)
    (hq : HasLaw q (ρ.prod (stdGaussian E)) ν)
    (hx : Measurable X) (hi : MemLp X 2 μ) (hs : ∀ j, 0 < S j)
    (hy : Measurable Y) (hj : MemLp Y 2 ρ) (ht : ∀ j, 0 < T j)
    {D : Ξ → E} (hd : MemLp D 2 ν)
    (he : ∀ᵐ w ∂ν, output e S X (p w) = output e T Y (q w) + D w) :
    H e μ X S ≤ H e ρ Y T +
      2 * (∫ w, ⟪score (ρ.map (inverseRoot e T ∘ Y))
        ((inverseRoot e T ∘ Y) (q w).1+(q w).2), inverseRoot e T (D w)⟫ ∂ν) +
      ∫ w, ‖inverseRoot e T (D w)‖^2 ∂ν := by
  have := hp.isProbabilityMeasure
  have hm := (inverseRoot e T).continuous.measurable.comp hy
  have : IsProbabilityMeasure (ρ.map (inverseRoot e T ∘ Y)) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  obtain ⟨ha,hA⟩ := pulled_loss e S μ hp hx hi hs
  obtain ⟨hb,hB⟩ := pulled_loss e T ρ hq hy hj ht
  have hv := hd.continuousLinearMap_comp (inverseRoot e T)
  have hw : Integrable (fun w => ⟪score (ρ.map (inverseRoot e T ∘ Y))
      ((inverseRoot e T ∘ Y) (q w).1+(q w).2),inverseRoot e T (D w)⟫) ν :=
    Heat.pair_int (hq.memLp_comp (score_lp ρ _ hm)) hv
  have hu := entropy_compare (pdf_meas e S μ hx) (pdf_pos e S μ hx hs)
    ((output_law e S μ hx hs).fun_comp hp) (pdf_meas e T ρ hy) (pdf_pos e T ρ hy ht)
    ((output_law e T ρ hy ht).fun_comp hq) ha hb
    (hw.fun_add (hv.norm.integrable_sq.div_const 2))
  have hh := hu (by
    filter_upwards [he] with w h
    have hc : 0 < C := by unfold GaussianList.mass; positivity
    have hd' := (inv_pos.mpr (det_positive T ht)).ne'
    rw [h,pdf,pdf,map_add,output,map_add,inv_rootMap e T ht,
      log_mul hd' (mul_pos hc (positive _ _)).ne',log_mul hd' (mul_pos hc (positive _ _)).ne',
      log_mul hc.ne' (positive _ _).ne',log_mul hc.ne' (positive _ _).ne']
    simp only [Function.comp_apply]
    linarith only [tangent (ρ.map (inverseRoot e T ∘ Y))
      (inverseRoot e T (Y (q w).1)+(q w).2) (inverseRoot e T (D w))])
  rw [integral_add hw (hv.norm.integrable_sq.div_const 2),integral_div] at hh
  linarith only [hh,hA,hB]

end Six.EntranceReal.RealFlow
