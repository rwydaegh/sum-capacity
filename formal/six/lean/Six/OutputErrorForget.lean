import Six.OutputErrorLaw
import Six.OutputErrorReduce
import Six.OutputErrorData
import Six.OutputErrorObserve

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

def record (L : Ω → B) (X : Ω → E) (t : ℝ) (z : Ω × E) :=
  (L z.1,inverseDev t • X z.1 + z.2)

theorem field_tests (hL : Measurable L) (hx : Measurable X) (t : ℝ) :
    Tests (μ.prod γ) (record L X t) (field μ L X t) Prod.snd := by
  have := (Measure.isProbabilityMeasure_map_iff hL.aemeasurable).mpr
    (inferInstance : IsProbabilityMeasure μ)
  exact pulled_tests (μ.map L) (condDistrib id L μ) (X := fun x => inverseDev t • X x)
    (hx.const_smul (inverseDev t)) (sample_preserves μ hL)

variable {Ξ : Type} [MeasurableSpace Ξ] [StandardBorelSpace Ξ] [Nonempty Ξ]
    {ν : Measure Ξ} [IsProbabilityMeasure ν] {D : Ξ → C} {f : Ξ → Ω}

theorem score_pull_refine (hL : Measurable L) (hx : Measurable X) (hi : MemLp X 2 μ)
    (p : ℝ) (ht : 0 < t) (hd : Measurable D) (hf : MeasurePreserving f ν μ)
    {G : C → B} (hg : Measurable G) (he : G ∘ D = L ∘ f) :
    score μ L X p t ≤ score ν D (X ∘ f) p t := by
  let A (z : Ω × E) := (1/(p+t)) • (X z.1 + √t • z.2)
  have hz : MemLp (fun z : Ω × E => z.2) 2 (μ.prod γ) := IsGaussian.memLp_two_id.comp_snd μ
  have ha : MemLp A 2 (μ.prod γ) :=
    ((hi.comp_fst γ).add (hz.const_smul (√t))).const_smul (1/(p+t))
  let F := Prod.map f (id : E → E)
  have hm : MeasurePreserving F (ν.prod γ) (μ.prod γ) := hf.prod (MeasurePreserving.id γ)
  have hr : Measurable (record L X t) := (hL.comp measurable_fst).prodMk
    (((hx.comp measurable_fst).const_smul (inverseDev t)).add measurable_snd)
  have hc := (field_tests μ hL hx t).pull hr (field_lp μ hL hx t) hz hm
  have hu : Tests (ν.prod γ) (record L X t ∘ F) (field ν D (X ∘ f) t) Prod.snd := by
    have hq : record L X t ∘ F = Prod.map G id ∘ record D (X ∘ f) t := by
      funext z
      exact Prod.ext (congrFun he z.1).symm rfl
    rw [hq]
    exact (field_tests ν hd (hx.comp hf.measurable) t).forget (hg.prodMap measurable_id)
  let J := condDistrib id L μ
  let H (z : B × E) := inverseDev t • mixed J (fun x => inverseDev t • X x) z -
    (1/(p+t)) • (√t • z.2)
  have hH : Measurable H :=
    ((mixed_meas J (fun x => inverseDev t • X x) (hx.const_smul (inverseDev t))).const_smul
      (inverseDev t)).sub ((measurable_snd.const_smul (√t)).const_smul (1/(p+t)))
  have hb (z : Ω × E) : inverseDev t • field μ L X t z - A z = H (record L X t z) := by
    have hq : √t • (inverseDev t • X z.1 + z.2) = X z.1 + √t • z.2 := by
      rw [smul_add,smul_smul,show √t*inverseDev t = 1 from mul_inv_cancel₀ (sqrt_pos.mpr ht).ne',
        one_smul]
    change _ = inverseDev t • field μ L X t z - (1/(p+t)) •
      (√t • (inverseDev t • X z.1 + z.2))
    rw [hq]
  have hh : Integrable (fun z => ‖inverseDev t • field μ L X t z - A z‖^2) (μ.prod γ) :=
    (((field_lp μ hL hx t).const_smul (inverseDev t)).sub ha).norm.integrable_sq
  refine le_trans (hm.hasLaw.integral_comp hh.aestronglyMeasurable).symm.le ?_
  exact relative_tests hu hc (field_lp ν hd (hx.comp hf.measurable) t)
    ((field_lp μ hL hx t).comp_measurePreserving hm) (ha.comp_measurePreserving hm)
    (inverseDev t) hH (fun z => hb (F z))

end Six.OutputError.Gaussian
