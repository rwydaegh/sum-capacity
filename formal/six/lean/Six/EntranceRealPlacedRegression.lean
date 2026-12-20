import Six.EntranceRealPlacedMoments
import Six.RealFlowSamples

/-! The full output score is a valid test of the conditional residual.
Its growth is at most linear, even for an arbitrary distribution of
the output centers. -/

noncomputable section
namespace Six.EntranceReal.Classes.Placement

open MeasureTheory ProbabilityTheory HeatBlocks Letters Letters.Channel
  Comparison Comparison.TwoRows Finset Real RealFlow
open scoped RealInnerProductSpace

variable {ι κ κ' Ω W E : Type} [Fintype ι] [Fintype κ] [Fintype κ']
    [MeasurableSpace Ω] {n : ℕ} {a : Classes ι κ (Space n) Ω}
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace W]
    {k : Constants} {v : Reference} {b : Heats} {u : ℝ}
    {row : κ' → Option Bool} {e : OrthonormalBasis κ' ℝ E}
    {μ : Measure W} {S : κ' → ℝ} {X Q : W → E}
    (h : Placement a k v b u row e μ S X Q)

local notation "γ" => stdGaussian E
local notation "D" => (Ω × ι) × Space n
local notation "T" => a.S k v b u
variable [IsProbabilityMeasure μ]

set_option maxHeartbeats 650000 in
theorem regression (hX : Measurable X) (hs : ∀ i, 0 < (T) i) (l : Bool) :
    (∑ j ∈ univ.filter (fun j => row j = some l),
      ∫ w, h.F.val j w * RealFlow.component e μ X S j w ∂μ.prod γ) =
    ∑ j ∈ univ.filter (fun j => row j = some l),
      ∫ w, (gaussianScore e μ S).val j w * RealFlow.component e μ X S j w ∂μ.prod γ := by
  let P := μ.map (inverseRoot e S ∘ X)
  let : IsProbabilityMeasure P :=
    (Measure.isProbabilityMeasure_map_iff
      ((inverseRoot e S).continuous.measurable.comp hX).aemeasurable).mpr inferInstance
  rw [h.sum,h.sum]
  refine sum_congr rfl fun j _ => ?_
  let i := h.axis j
  let g (w : Ω) (z : Space n) :=
    (√(S i))⁻¹ * ⟪e i,Mixture.score P (h.c w + h.A z)⟫
  let Y (z : D) := g z.1.1 (a.residual k v b u z)
  have hi (w : Ω) (r : ι) :
      MemLp (fun z => g w (a.Z k v b u w r z)) 2 (stdGaussian (Space n)) := by
    have hu : MemLp (fun z => a.Z k v b u w r z) 2 (stdGaussian (Space n)) :=
      (memLp_const (a.X w r)).add
        (IsGaussian.memLp_two_id.continuousLinearMap_comp (rootMap a.e T))
    have ht := test_lp P ((memLp_const (h.c w)).add (hu.continuousLinearMap_comp h.A))
    exact (ht.continuousLinearMap_comp (innerSL ℝ (e i))).const_mul _
  have hj : MemLp Y 2 a.draw := by
    have hu : MemLp (fun z : D => h.c z.1.1) 2 a.draw := a.label_law.memLp_comp h.hc
    have ht := test_lp P (hu.add ((a.residual_lp k v b u).continuousLinearMap_comp h.A))
    exact (ht.continuousLinearMap_comp (innerSL ℝ (e i))).const_mul _
  have ht := a.draw_test k v b u j hs g hi hj
  have he : ∀ᵐ w ∂μ.prod γ, RealFlow.component e μ X S i w = Y (h.point w) := by
    filter_upwards [h.output] with w hw
    rw [RealFlow.component,hw]
  refine Eq.trans ?_ (ht.trans (Eq.symm ?_))
  · refine Eq.trans ?_ (h.law.integral_comp
      ((a.coordinate_lp k v b u j).integrable_mul hj).aestronglyMeasurable)
    refine integral_congr_ae ?_
    filter_upwards [he] with w hw
    rw [h.F_val]
    exact congrArg (fun r : ℝ => a.coordinate k v b u j (h.point w) * r) hw
  · refine Eq.trans ?_ (h.law.integral_comp
      ((a.Gaxis_lp k v b u j).integrable_mul hj).aestronglyMeasurable)
    refine integral_congr_ae ?_
    filter_upwards [he,h.noise j] with w hw hn
    exact congrArg₂ (· * ·) hn hw

end Six.EntranceReal.Classes.Placement
