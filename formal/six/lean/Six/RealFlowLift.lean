import Six.LowTransport
import Mathlib.Probability.HasLaw

/-! Extend an arbitrary experiment by sampling a prescribed joint
law over an existing marginal. Only the added variable needs a
standard Borel space. -/

noncomputable section
namespace Six.EntranceReal.RealFlow

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

variable {Ω A B : Type} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace B]
    [StandardBorelSpace B] [Nonempty B] {P : Measure Ω} [IsProbabilityMeasure P]
    {x : Ω → A}

theorem extend_joint {ρ : Measure (A × B)} [IsProbabilityMeasure ρ]
    (h : HasLaw x ρ.fst P) :
    ∃ ν : Measure (Ω × B), MeasurePreserving Prod.fst ν P ∧
      HasLaw (fun w => (x w.1,w.2)) ρ ν := by
  let f := h.aemeasurable.mk x
  have hf : Measurable f := h.aemeasurable.measurable_mk
  have he : x =ᵐ[P] f := h.aemeasurable.ae_eq_mk
  let ν := P ⊗ₘ ρ.condKernel.comap f hf
  have hp : MeasurePreserving Prod.fst ν P :=
    ⟨measurable_fst,Measure.fst_compProd _ _⟩
  have hm := LowTransport.lift_plan (P := P) hf ρ
    (h.map_eq.symm.trans (Measure.map_congr he))
  refine ⟨ν,hp,hm.hasLaw.congr ?_⟩
  filter_upwards [hp.quasiMeasurePreserving.ae he] with w hw
  change (x w.1,w.2) = (f w.1,w.2)
  rw [hw]

theorem extend_copy [MeasurableEq A] {ρ : Measure B} [IsProbabilityMeasure ρ]
    {y : B → A} (hy : Measurable y) (h : HasLaw x (ρ.map y) P) :
    ∃ ν : Measure (Ω × B), MeasurePreserving Prod.fst ν P ∧
      MeasurePreserving Prod.snd ν ρ ∧ ∀ᵐ w ∂ν, x w.1 = y w.2 := by
  let π := ρ.map (fun z => (y z,z))
  have hm := hy.prodMk (measurable_id (α := B))
  have : IsProbabilityMeasure π := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr
    inferInstance
  have he : π.fst = ρ.map y := Measure.fst_map_prodMk hy measurable_id
  have hx : HasLaw x π.fst P := he.symm ▸ h
  obtain ⟨ν,hp,hl⟩ := extend_joint hx
  have hs : HasLaw Prod.snd ρ π :=
    ⟨measurable_snd.aemeasurable,(Measure.snd_map_prodMk hy measurable_id).trans Measure.map_id⟩
  refine ⟨ν,hp,(hs.comp hl).measurePreserving measurable_snd,?_⟩
  have hi : ∀ᵐ z ∂π, z.1 = y z.2 :=
    (ae_map_iff hm.aemeasurable
      (measurableSet_eq_fun measurable_fst (hy.comp measurable_snd))).mpr
        (ae_of_all _ fun _ => rfl)
  exact (hl.ae_iff (measurableSet_setOfPred.mp
    (measurableSet_eq_fun measurable_fst (hy.comp measurable_snd)))).mpr hi

end Six.EntranceReal.RealFlow
