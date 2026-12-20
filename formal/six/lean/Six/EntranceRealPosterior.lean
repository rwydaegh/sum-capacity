import Six.EntranceRealDisclosure

/-! Any measurable additional observation of the original experiment
induces a finite posterior. The resulting label and symbol law is
exactly its physical joint law, including zero-probability classes. -/

noncomputable section
namespace Six.EntranceReal

open MeasureTheory ProbabilityTheory Letters Letters.Entropy Letters.Channel
open scoped ENNReal ProbabilityTheory

variable {ι Ω W : Type} [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [MeasurableSpace Ω] [MeasurableSpace W]

def finiteLaw (μ : Measure ι) [IsProbabilityMeasure μ] : Law ι where
  prob i := μ.real {i}
  nonneg _ := measureReal_nonneg
  total := by simp

theorem finiteLaw_dist (μ : Measure ι) [IsProbabilityMeasure μ] :
    (finiteLaw μ).dist = μ := by
  classical
  refine Measure.ext_of_singleton fun i => ?_
  have he : (finiteLaw μ).dist {i} = ENNReal.ofReal ((finiteLaw μ).prob i) := by
    simp [Law.dist, Set.indicator, Set.mem_singleton_iff]
  rw [he]
  exact ENNReal.ofReal_toReal (measure_ne_top μ {i})

theorem finiteLaw_measurable (K : Kernel Ω ι) [IsMarkovKernel K] :
    Measurable (fun z => (finiteLaw (K z)).prob) :=
  Measurable.of_eval fun i => (K.measurable_coe (measurableSet_singleton i)).ennreal_toReal

namespace Classes

variable {κ Ω' : Type} [Fintype κ] [MeasurableSpace Ω'] {n : ℕ}
    (a : Classes ι κ (Space n) Ω)
    (μ : Measure W) [IsProbabilityMeasure μ] {L : W → Ω'} {R : Ω' → Ω} {I : W → ι}

omit [MeasurableSpace ι] [MeasurableSingletonClass ι] [IsProbabilityMeasure μ] in
theorem label_map (hL : Measurable L) (hR : Measurable R)
    (h : MeasurePreserving (R ∘ L) μ a.μ) :
    MeasurePreserving R (μ.map L) a.μ := by
  exact ⟨hR,by rw [Measure.map_map hR hL,h.map_eq]⟩

variable [StandardBorelSpace ι] [Nonempty ι]

theorem posterior_exists (hL : Measurable L) (hR : Measurable R)
    (h : MeasurePreserving (R ∘ L) μ a.μ) (hi : Measurable I) :
    letI : IsProbabilityMeasure (μ.map L) :=
      (Measure.isProbabilityMeasure_map_iff hL.aemeasurable).mpr inferInstance
    ∃ (p : Ω' → Law ι) (hp : Measurable (fun z => (p z).prob)),
      (μ.map L) ⊗ₘ (a.refine p (a.label_map μ hL hR h) hp).posterior =
        μ.map (fun w => (L w,I w)) := by
  let : IsProbabilityMeasure (μ.map L) :=
    (Measure.isProbabilityMeasure_map_iff hL.aemeasurable).mpr inferInstance
  let K := condDistrib I L μ
  let p := fun z => finiteLaw (K z)
  have hp := finiteLaw_measurable K
  refine ⟨p,hp,?_⟩
  have he : (a.refine p (a.label_map μ hL hR h) hp).posterior = K :=
    Kernel.ext fun z => finiteLaw_dist (K z)
  rw [he]
  exact compProd_map_condDistrib hL.aemeasurable hi.aemeasurable

end Classes
end Six.EntranceReal
