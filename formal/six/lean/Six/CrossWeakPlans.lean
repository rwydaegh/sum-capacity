import Six.WeakMinimum

/-! # The two Gaussian partners of the interfering word

A coupling of the high block and a Gaussian is used only through its
two marginals and its quadratic cost. The final comparison retains
separate weak and high costs until the change of scale.
-/

noncomputable section
namespace Six.CrossWeak

open MeasureTheory ProbabilityTheory Letters.Channel GaussianInputs WeakTransport LowTransport
open scoped ENNReal

variable {l m : ℕ}

def Partner (P : Measure (Space m)) (q K : ℝ) : Prop :=
  ∃ π : Measure (Space m × Space m), IsProbabilityMeasure π ∧
    π.fst = P ∧ π.snd = normal m q ∧
    Integrable (fun z => ‖z.1 - z.2‖^2) π ∧ (∫ z, ‖z.1 - z.2‖^2 ∂π) ≤ K

inductive PairPlan (P Q : Measure (Space l × Space m)) (K L : ℝ) : Prop
  | intro {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (X Y : Ω → Space l × Space m) (hx : MeasurePreserving X μ P) (hy : MeasurePreserving Y μ Q)
      (hz : Integrable (fun ω => ‖(X ω).1 - (Y ω).1‖^2) μ)
      (hw : Integrable (fun ω => ‖(X ω).2 - (Y ω).2‖^2) μ)
      (hc : (∫ ω, ‖(X ω).1 - (Y ω).1‖^2 ∂μ) ≤ K)
      (hd : (∫ ω, ‖(X ω).2 - (Y ω).2‖^2 ∂μ) ≤ L) : PairPlan P Q K L

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {W Y : Ω → Space m} {Z N : Ω → Space l} {q r H : ℝ}

theorem Partner.of_map {A B : Ω → Space m} (ha : Measurable A) (hb : Measurable B)
    (hg : μ.map B = normal m q) (hi : Integrable (fun ω => ‖A ω - B ω‖^2) μ)
    (hc : (∫ ω, ‖A ω - B ω‖^2 ∂μ) ≤ H) : Partner (μ.map A) q H := by
  let π := μ.map (fun ω => (A ω,B ω))
  have hm := ha.prodMk hb
  have he : Measurable (fun z : Space m × Space m => ‖z.1-z.2‖^2) := by fun_prop
  refine ⟨π,(Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance,
    Measure.fst_map_prodMk ha hb,(Measure.snd_map_prodMk ha hb).trans hg,?_,?_⟩
  · exact (integrable_map_measure he.aestronglyMeasurable hm.aemeasurable).mpr hi
  · exact (integral_map hm.aemeasurable he.aestronglyMeasurable).trans_le hc

end Six.CrossWeak
