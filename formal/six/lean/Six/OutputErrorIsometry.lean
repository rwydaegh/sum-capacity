import Six.OutputErrorTests
import Six.OutputErrorReduce
import Six.OutputErrorLaw

/-! # Transporting the regression through a change of active basis

The independent letter of the direct sender may also be revealed.
The regression of the other sender's clean high noise is unchanged.
-/

noncomputable section
namespace Six.OutputError

open Letters MeasureTheory ProbabilityTheory Smoothed Real
open scoped ENNReal ProbabilityTheory RealInnerProductSpace

variable {E F Ω Ξ B : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F]
    [MeasurableSpace Ω] [MeasurableSpace Ξ] [MeasurableSpace B]
    {μ : Measure Ω} {ν : Measure Ξ} (e : E ≃ₗᵢ[ℝ] F)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem Tests.isometry {V : Ω → B} {X Y : Ω → E} (h : Tests μ V X Y) :
    Tests μ V (e ∘ X) (e ∘ Y) := by
  intro G hG hg
  have he := h (e.symm ∘ G) (e.symm.continuous.measurable.comp hG)
    (hg.continuousLinearMap_comp e.symm.toContinuousLinearEquiv.toContinuousLinearMap)
  simpa only [Function.comp_apply,LinearIsometryEquiv.inner_map_eq_flip] using he

namespace Gaussian

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {X : Ω → E} {L : Ω → B}
    {p t : ℝ}

local notation "γ" => stdGaussian E
local notation "η" => stdGaussian F
local notation "M" => Measure.prod (μ.prod ν) η

def turnSample (z : (Ω × Ξ) × F) := ((z.1.1,e.symm z.2),z.1.2)

theorem turn_law :
    MeasurePreserving (turnSample e) M ((μ.prod γ).prod ν) := by
  have h : MeasurePreserving e.symm η γ :=
    ⟨e.symm.continuous.measurable,stdGaussian_map e.symm⟩
  exact (measurePreserving_prodAssoc μ γ ν).symm.comp
    (((MeasurePreserving.id μ).prod Measure.measurePreserving_swap).comp
      ((measurePreserving_prodAssoc μ ν γ).comp ((MeasurePreserving.id (μ.prod ν)).prod h)))

def turnField (S : Ω × E → E) (z : (Ω × Ξ) × F) := e (S (turnSample e z).1)

theorem turn_lp {S : Ω × E → E} (hi : MemLp S 2 (μ.prod γ)) :
    MemLp (turnField (Ξ := Ξ) e S) 2 M :=
  ((hi.comp_fst ν).comp_measurePreserving (turn_law e)).continuousLinearMap_comp
    e.toContinuousLinearEquiv.toContinuousLinearMap

theorem turn_tests {S : Ω × E → E} {V : Ω × E → B}
    (h : Tests (μ.prod γ) V S Prod.snd) (hv : Measurable V) (hi : MemLp S 2 (μ.prod γ)) :
    Tests M (fun z => (V (turnSample e z).1,z.1.2)) (turnField e S) Prod.snd := by
  have hz : MemLp (fun z : Ω × E => z.2) 2 (μ.prod γ) := IsGaussian.memLp_two_id.comp_snd μ
  have hp := h.product (ν := ν) hv hi hz
  have hh := hp.pull ((hv.comp measurable_fst).prodMk measurable_snd)
    (hi.comp_fst ν) (hz.comp_fst ν) (turn_law e)
  have he := hh.isometry e
  have hx : e ∘ ((Prod.snd ∘ Prod.fst) ∘ turnSample (Ω := Ω) (Ξ := Ξ) e) = Prod.snd := by
    funext z
    exact e.apply_symm_apply _
  rw [hx] at he
  exact he

theorem turn_energy {S : Ω × E → E} (hs : MemLp S 2 (μ.prod γ)) (hi : MemLp X 2 μ)
    (p t : ℝ) :
    (∫ z, ‖inverseDev t • turnField e S z -
      (1/(p+t)) • (e (X z.1.1) + √t • z.2)‖^2 ∂M) =
      ∫ z, ‖inverseDev t • S z - (1/(p+t)) • (X z.1 + √t • z.2)‖^2 ∂μ.prod γ := by
  let G (z : Ω × E) := inverseDev t • S z - (1/(p+t)) • (X z.1 + √t • z.2)
  have hz : MemLp (fun z : Ω × E => z.2) 2 (μ.prod γ) := IsGaussian.memLp_two_id.comp_snd μ
  have hh : MemLp G 2 (μ.prod γ) :=
    (hs.const_smul (inverseDev t)).sub
      (((hi.comp_fst γ).add (hz.const_smul (√t))).const_smul (1/(p+t)))
  have hp : MeasurePreserving (fun z => (turnSample e z).1) M (μ.prod γ) :=
    measurePreserving_fst.comp (turn_law e)
  refine Eq.trans ?_ (hp.hasLaw.integral_comp hh.norm.integrable_sq.aestronglyMeasurable)
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  change _ = ‖G (turnSample e z).1‖^2
  rw [← e.norm_map (G (turnSample e z).1)]
  simp only [G,turnField,turnSample,map_sub,map_smul,map_add,LinearIsometryEquiv.apply_symm_apply]

end Gaussian
end Six.OutputError
