import Six.HighMeasured
import Mathlib.MeasureTheory.Function.FactorsThrough

/-! # Independence of functions of the retained observation -/

noncomputable section
namespace Six.HighShared

open MeasureTheory ProbabilityTheory

variable {Ω A B C : Type} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace B]
  [MeasurableSpace C] [StandardBorelSpace B] [Nonempty B]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ν : Measure C} [IsProbabilityMeasure ν]
  {ρ : Measure (Ω × C)} {f : Ω → A} {g : Ω → B}

theorem retain (hf : Measurable f) (hg : Measurable[MeasurableSpace.comap f inferInstance] g)
    (hp : MeasurePreserving (fun z => (f z.1,z.2)) ρ ((μ.map f).prod ν)) :
    MeasurePreserving (fun z => (g z.1,z.2)) ρ ((μ.map g).prod ν) := by
  obtain ⟨h,hh,rfl⟩ := hg.exists_eq_measurable_comp
  have ha : MeasurePreserving h (μ.map f) (μ.map (h ∘ f)) :=
    ⟨hh,Measure.map_map hh hf⟩
  exact (ha.prod (MeasurePreserving.id ν)).comp hp

end Six.HighShared
