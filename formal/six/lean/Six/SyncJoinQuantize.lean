import Six.SyncJoinApprox
import Six.SyncJoinEntry
import Six.SyncJoinTags

/-! Independent finite approximations of the two centered inputs.
The finite laws are genuine words, with the original sample space
retained as a coupling for all their moments and entropy limits. -/

noncomputable section
namespace Six.SyncJoin
open MeasureTheory ProbabilityTheory Letters Letters.Channel Filter Real
open scoped Topology ENNReal

variable {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ν : Measure Ξ} [IsProbabilityMeasure ν]
    {n : ℕ} {X : Ω → Space n}

structure Sample (μ : Measure Ω) (n : ℕ) where
  word : Word n
  index : Ω → word.I
  law : MeasurePreserving index μ word.p.dist

def Sample.draw (q : Sample μ n) := q.word.X ∘ q.index

private theorem finite_index {ι : Type} [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {I : Ω → ι} (hm : Measurable I) : MeasurePreserving I μ (Smoothed.law μ I).dist := by
  classical
  refine ⟨hm, Measure.ext_of_singleton fun i => ?_⟩
  have hp : IsProbabilityMeasure (μ.map I) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  have he : (Smoothed.law μ I).dist {i} = ENNReal.ofReal ((Smoothed.law μ I).prob i) := by
    simp [Entropy.Law.dist, Set.indicator, Set.mem_singleton_iff]
  rw [he]
  exact (ENNReal.ofReal_toReal (measure_ne_top (μ.map I) {i})).symm

theorem finite_sample (hm : Measurable X) (hi : MemLp X 2 μ) (k : ℕ) :
    ∃ q : Sample μ n, q.draw = fun ω => Quantize.centeredQuantizer μ X k (X ω) := by
  let Q := Quantize.centeredQuantizer μ X k
  let I : Ω → Q.range := fun ω => ⟨Q (X ω), Q.mem_range_self _⟩
  let u : Q.range → Space n := Subtype.val
  have hI : Measurable I := (Q.measurable.comp hm).subtype_mk
  have hp := finite_index (μ := μ) hI
  have hu : Measurable u := measurable_subtype_coe
  have hc : ∑ i, (Smoothed.law μ I).prob i • u i = 0 := by
    rw [← Entropy.Law.integral_dist, ← hp.hasLaw.integral_comp hu.aestronglyMeasurable]
    exact Quantize.centeredQuantizer_mean hi k
  let z : Word n := { I := Q.range, p := Smoothed.law μ I, X := u, centered := hc }
  exact ⟨⟨z, I, hp⟩, rfl⟩

theorem quantized (hm : Measurable X) (hi : MemLp X 2 μ) (hc : ∫ ω, X ω ∂μ = 0) :
    ∃ q : ℕ → Sample μ n, Approx μ X (fun l => (q l).draw) := by
  choose q hq using finite_sample hm hi
  refine ⟨q,hm,fun l => (measurable_of_finite _).comp (q l).law.measurable,?_,?_⟩
  · have ht : Tendsto (fun l => ∫ ω, Quantize.quantizer l (X ω) ∂μ) atTop (𝓝 0) := by
      nth_rw 1 [← hc]
      refine tendsto_integral_of_dominated_convergence (fun ω => ‖X ω‖)
        (fun l => ((Quantize.quantizer l).measurable.comp hm).aestronglyMeasurable)
        (hi.integrable (by norm_num)).norm
        (fun l => ae_of_all _ fun ω => Quantize.norm_le l (X ω))
        (ae_of_all _ fun ω => Quantize.tendsto_quantizer (X ω))
    intro ω
    simp_rw [hq]
    have hd := (Quantize.tendsto_quantizer (X ω)).sub ht
    rw [sub_zero] at hd
    exact hd
  · let c := ∫ ω, ‖X ω‖ ∂μ
    have hc' (l) : ‖∫ ω, Quantize.quantizer l (X ω) ∂μ‖ ≤ c := by
      refine (norm_integral_le_integral_norm _).trans ?_
      exact integral_mono ((Quantize.quantized_memLp hi l).integrable (by norm_num)).norm
        (hi.integrable (by norm_num)).norm (fun ω => Quantize.norm_le l (X ω))
    have hu := (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hi
    refine ⟨_, (hu.add (integrable_const (c^2))).const_mul 2, fun l ω => ?_⟩
    rw [hq]
    change ‖Quantize.quantizer l (X ω) - ∫ t, Quantize.quantizer l (X t) ∂μ‖^2 ≤
      2*(‖X ω‖^2+c^2)
    refine (pow_le_pow_left₀ (norm_nonneg _)
      ((norm_sub_le _ _).trans (add_le_add (Quantize.norm_le l _) (hc' l))) 2).trans ?_
    nlinarith only [sq_nonneg (‖X ω‖-c)]

end Six.SyncJoin
