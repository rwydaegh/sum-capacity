import Six.HighJoint
import Six.LabelClass

/-! Directional second moments of the posterior residual on the physical
experiment. The bound holds also when some classes have zero weight. -/

noncomputable section
namespace Six.MeanCov

open MeasureTheory ProbabilityTheory Letters Letters.Channel Letters.Entropy
  FrameBridge FrameLabel PilotCharge Comparison AngleBridge
open scoped RealInnerProductSpace

section Kernel

variable {Ω Y A I : Type} [MeasurableSpace Ω] [MeasurableSpace Y]
    [MeasurableSpace A] [MeasurableSpace I] [Fintype I] [MeasurableSingletonClass I]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ν : Measure Y} [IsProbabilityMeasure ν]
    {W : Kernel Y A} [IsMarkovKernel W] {K : Kernel (Y × A) I} [IsMarkovKernel K]
    {L : Ω → Y × A} {C : Ω → I} {m : ℕ}

theorem posterior_integral (hL : Measurable L) (hC : Measurable C)
    (hj : μ.map (fun ω => (L ω, C ω)) = (ν ⊗ₘ W) ⊗ₘ K)
    (f : I → Space m) (q : Space m → ℝ) (hq : Measurable q) (hn : ∀ z, 0 ≤ q z)
    (hi : Integrable (fun ω => q (f (C ω) - μ[f ∘ C | MeasurableSpace.comap L inferInstance] ω)) μ) :
    (∫ ω, q (f (C ω) - μ[f ∘ C | MeasurableSpace.comap L inferInstance] ω) ∂μ) =
      ∫ y, ∫ a, ∫ i, q (f i - ∫ b, f b ∂K (y,a)) ∂K (y,a) ∂W y ∂ν := by
  have : Nonempty I := Nonempty.map C (nonempty_of_isProbabilityMeasure μ)
  have he : μ.map L = ν ⊗ₘ W := by
    rw [← Measure.fst_map_prodMk hL hC, hj, Measure.fst_compProd]
  have hc := condDistrib_ae_eq_of_measure_eq_compProd_of_measurable hL hC (κ := K) (μ := μ)
    (by rw [hj, he])
  have hf := (measurable_of_finite f).stronglyMeasurable
  have hif : Integrable (f ∘ C) μ := Integrable.of_finite.comp_measurable hC
  have hm := condExp_ae_eq_integral_condDistrib hL hC.aemeasurable hf hif
  let G (z : (Y × A) × I) := q (f z.2 - ∫ b, f b ∂K z.1)
  have hg : Measurable G :=
    hq.comp (((measurable_of_finite f).comp measurable_snd).sub
      ((hf.integral_kernel (κ := K)).measurable.comp measurable_fst))
  have hcomp : (fun ω => q (f (C ω) - μ[f ∘ C | MeasurableSpace.comap L inferInstance] ω)) =ᵐ[μ]
      G ∘ (fun ω => (L ω, C ω)) := by
    filter_upwards [hm, ae_of_ae_map hL.aemeasurable hc] with ω hw hk
    change q (f (C ω) - μ[fun w => f (C w) | MeasurableSpace.comap L inferInstance] ω) = _
    rw [hw, hk]
    rfl
  have hLC := (hL.prodMk hC).aemeasurable (μ := μ)
  have hiG : Integrable G ((ν ⊗ₘ W) ⊗ₘ K) := by
    rw [← hj, integrable_map_measure hg.aestronglyMeasurable hLC]
    exact hi.congr hcomp
  have hinner := ((Measure.integrable_compProd_iff hiG.1).mp hiG).2
  have hnG (z : (Y × A) × I) : ‖G z‖ = G z := Real.norm_of_nonneg (hn _)
  simp_rw [hnG] at hinner
  rw [integral_congr_ae hcomp, Function.comp_def, ← integral_map hLC hg.aestronglyMeasurable, hj,
    Measure.integral_compProd hiG, Measure.integral_compProd hinner]

end Kernel

end Six.MeanCov
