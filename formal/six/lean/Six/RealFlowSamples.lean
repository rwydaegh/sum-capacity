import Six.RealFlowAxes
import Six.RealFlowBlock

/-! The physical output score, signal and residual in the same L² space.
For a Gaussian residual the output score identity gives the regression
term. A conditional residual needs only a test against the output score
and its own moment identities. -/

noncomputable section
namespace Six.EntranceReal.RealFlow

open MeasureTheory ProbabilityTheory Finset Real
open scoped RealInnerProductSpace

variable {κ Ω Ξ E : Type} [Fintype κ] [MeasurableSpace Ω] [MeasurableSpace Ξ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (e : OrthonormalBasis κ ℝ E) (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X Q : Ω → E} (hX : Measurable X) (hQ : MemLp Q 2 μ) (S : κ → ℝ)

local notation "γ" => stdGaussian E

def observed (F Z : Family κ (μ.prod γ)) : Samples κ (μ.prod γ) where
  S := ⟨component e μ X S, component_lp e μ hX S⟩
  Q := ⟨fun j w => ⟪e j,Q w.1⟫,fun j =>
    (hQ.comp_fst γ).continuousLinearMap_comp (innerSL ℝ (e j))⟩
  F := F
  Z := Z

def gaussianResidual : Family κ (μ.prod γ) where
  val j w := √(S j) * ⟪e j,w.2⟫
  lp j := ((HeatBlocks.noise_lp e j).comp_snd μ).const_mul _

def gaussianScore : Family κ (μ.prod γ) where
  val j w := (√(S j))⁻¹ * ⟪e j,w.2⟫
  lp j := ((HeatBlocks.noise_lp e j).comp_snd μ).const_mul _

def trial := observed e μ hX hQ S (gaussianScore e μ S) (gaussianResidual e μ S)

variable (row : κ → Option Bool) {ν : Measure Ξ} {p : Ξ → Ω × E}

include hX in
theorem gaussian_regression (j : κ) (hs : 0 < S j) :
    (∫ w, component e μ X S j w * (gaussianScore e μ S).val j w ∂μ.prod γ) =
      ∫ w, component e μ X S j w ^ 2 ∂μ.prod γ := by
  have he (w : Ω × E) :
      component e μ X S j w * (gaussianScore e μ S).val j w =
        (S j)⁻¹ * (component e μ X S j w * (√(S j) * ⟪e j,w.2⟫)) := by
    simp only [gaussianScore]
    have hr := sqrt_pos.mpr hs
    field_simp
    rw [sq_sqrt hs.le]
    ring
  simp_rw [he,integral_const_mul,component_noise e μ hX S j hs,inv_mul_cancel_left₀ hs.ne']

include hQ in
theorem gaussian_centered (j : κ) :
    (∫ w, (gaussianScore e μ S).val j w * ⟪e j,Q w.1⟫ ∂μ.prod γ) = 0 := by
  have hi : MemLp (fun w : Ω × E => ⟪e j,Q w.1⟫) 2 (μ.prod γ) :=
    (hQ.comp_fst γ).continuousLinearMap_comp (innerSL ℝ (e j))
  have hh : Integrable (fun w => (gaussianScore e μ S).val j w * ⟪e j,Q w.1⟫) (μ.prod γ) :=
    ((gaussianScore e μ S).lp j).integrable_mul hi
  rw [integral_prod _ hh]
  simp only [gaussianScore,integral_mul_const,integral_const_mul,HeatBlocks.noise_mean,
    mul_zero,zero_mul,integral_zero]

private theorem noise_sq (j : κ) :
    (∫ w : Ω × E, ⟪e j,w.2⟫^2 ∂μ.prod γ) = 1 := by
  have h : (∫ w : Ω × E, ⟪e j,w.2⟫^2 ∂μ.prod γ) = ∫ z, ⟪e j,z⟫^2 ∂γ :=
    measurePreserving_snd.hasLaw.integral_comp (HeatBlocks.noise_lp e j).integrable_sq.aestronglyMeasurable
  exact h.trans (HeatBlocks.noise_second e j)

theorem gaussian_response (j : κ) (hs : 0 < S j) :
    (∫ w, (gaussianScore e μ S).val j w * (gaussianResidual e μ S).val j w ∂μ.prod γ) =
      1 := by
  refine Eq.trans ?_ (noise_sq e μ j)
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  simp only [gaussianScore,gaussianResidual]
  have hr := sqrt_pos.mpr hs
  field_simp

theorem gaussian_second (j : κ) (hs : 0 < S j) :
    (∫ w, (gaussianResidual e μ S).val j w ^ 2 ∂μ.prod γ) = S j := by
  simp only [gaussianResidual,mul_pow,sq_sqrt hs.le,integral_const_mul,noise_sq,mul_one]

set_option maxHeartbeats 850000 in
theorem trial_normal (hp : HasLaw p (μ.prod (stdGaussian E)) ν)
    (l : Bool) (T : ℝ) :
    (0 < T) →
    (∀ j, row j = some l → S j = T) →
    ((trial e μ hX hQ S).scores row hp l).F =
      T⁻¹ • ((trial e μ hX hQ S).scores row hp l).Z := by
  intro ht hs
  refine Family.pull_scale (gaussianScore e μ S) (gaussianResidual e μ S) row hp l T⁻¹ ?_
  intro j hj w
  simp only [gaussianScore,gaussianResidual,hs j hj]
  have hr := sqrt_pos.mpr ht
  field_simp
  rw [sq_sqrt ht.le,mul_comm]

set_option maxHeartbeats 850000 in
theorem observed_moments (hp : HasLaw p (μ.prod (stdGaussian E)) ν)
    (F Z : Family κ (μ.prod γ)) (l : Bool) (B A n T eZ eQ : ℝ) :
    (∀ j, row j = some l → 0 < S j) →
    ((∑ j ∈ univ.filter (fun j => row j = some l),
        ∫ w, F.val j w * component e μ X S j w ∂μ.prod γ) =
      ∑ j ∈ univ.filter (fun j => row j = some l),
        ∫ w, (gaussianScore e μ S).val j w * component e μ X S j w ∂μ.prod γ) →
    ((∑ j ∈ univ.filter (fun j => row j = some l),
        ∫ w, F.val j w * ⟪e j,Q w.1⟫ ∂μ.prod γ) = 0) →
    ((∑ j ∈ univ.filter (fun j => row j = some l),
        ∫ w, F.val j w * Z.val j w ∂μ.prod γ) = n) →
    ((∑ j ∈ univ.filter (fun j => row j = some l),
        ∫ w, Z.val j w^2 ∂μ.prod γ) = eZ + n*T) →
    ((∑ j ∈ univ.filter (fun j => row j = some l),
        ∫ w : Ω × E, ⟪e j,Q w.1⟫^2 ∂μ.prod γ) = eQ + n*(B-A)) →
    ((observed e μ hX hQ S F Z).scores row hp l).Moments B A n T eZ eQ := by
  intro hs hr hc hz h₂ hq
  refine Samples.moments (observed e μ hX hQ S F Z) row hp l B A n T eZ eQ ?_ hc hz h₂ hq
  simp only [observed,mul_comm (component e μ X S _ _)]
  rw [hr]
  refine sum_congr rfl fun j hj => ?_
  simp_rw [mul_comm ((gaussianScore e μ S).val j _)]
  exact gaussian_regression e μ hX S j (hs j (mem_filter.mp hj).2)

set_option maxHeartbeats 850000 in
theorem trial_moments (hp : HasLaw p (μ.prod (stdGaussian E)) ν)
    (l : Bool) (B A n T eQ : ℝ) :
    (0 < T) →
    (∀ j, row j = some l → S j = T) →
    (((univ.filter (fun j => row j = some l)).card : ℝ) = n) →
    ((∑ j ∈ univ.filter (fun j => row j = some l),
        ∫ w, ⟪e j,Q w⟫^2 ∂μ) = eQ + n*(B-A)) →
    ((trial e μ hX hQ S).scores row hp l).Moments B A n T 0 eQ := by
  intro ht hs hn hq
  have hpos (j : κ) (hj : row j = some l) : 0 < S j := (hs j hj).symm ▸ ht
  refine observed_moments e μ hX hQ S row hp (gaussianScore e μ S) (gaussianResidual e μ S)
    l B A n T 0 eQ hpos rfl ?_ ?_ ?_ ?_
  · exact sum_eq_zero fun j _ => gaussian_centered e μ hQ S j
  · have he (j : κ) (hj : j ∈ univ.filter (fun j => row j = some l)) :=
      gaussian_response e μ S j (hpos j (mem_filter.mp hj).2)
    rw [sum_congr rfl he, sum_const,nsmul_eq_mul,hn,mul_one]
  · have he (j : κ) (hj : j ∈ univ.filter (fun j => row j = some l)) :=
      (gaussian_second e μ S j (hpos j (mem_filter.mp hj).2)).trans (hs j (mem_filter.mp hj).2)
    rw [sum_congr rfl he,sum_const,nsmul_eq_mul,hn,zero_add]
  · refine Eq.trans ?_ hq
    refine sum_congr rfl fun j _ => ?_
    have hi : MemLp (fun w => ⟪e j,Q w⟫) 2 μ := hQ.continuousLinearMap_comp (innerSL ℝ (e j))
    exact measurePreserving_fst.hasLaw.integral_comp hi.integrable_sq.aestronglyMeasurable

end Six.EntranceReal.RealFlow
