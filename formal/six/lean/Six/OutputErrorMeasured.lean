import Six.OutputErrorLaw
import Six.OutputErrorReduce
import Six.OutputErrorData
import Six.OutputErrorGenerated

/-! # The clean score controls all the coarser pilot experiments

Observing the noisy label mean and the low pilot is a coarsening
of observing them together with the private reading. Both scores
are regressions of the same high noise.
-/

noncomputable section
namespace Six.OutputError.Gaussian

open Letters MeasureTheory ProbabilityTheory Smoothed Real
open scoped ENNReal ProbabilityTheory RealInnerProductSpace

variable {E Ω B C : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    [MeasurableSpace B] [MeasurableSpace C]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {L : Ω → B} {X : Ω → E}
    {p t : ℝ}

local notation "γ" => stdGaussian E

theorem measured_eq (hL : Measurable L) (hx : Measurable X) (hi : MemLp X 2 μ) (p t : ℝ) :
    Reading.measuredScore μ X L t (1/(p+t)) = score μ L X p t := by
  let f (z : Ω × E) := ‖inverseDev t • field μ L X t z -
    (1/(p+t)) • (X z.1 + √t • z.2)‖^2
  have hz : MemLp (fun z : Ω × E => z.2) 2 (μ.prod γ) := IsGaussian.memLp_two_id.comp_snd μ
  have hf : Integrable f (μ.prod γ) :=
    (((field_lp μ hL hx t).const_smul (inverseDev t)).sub
      (((hi.comp_fst γ).add (hz.const_smul (√t))).const_smul
        (1/(p+t)))).norm.integrable_sq
  exact (measurePreserving_fst (μ := μ.prod γ) (ν := γ)).hasLaw.integral_comp hf.aestronglyMeasurable

end Six.OutputError.Gaussian
