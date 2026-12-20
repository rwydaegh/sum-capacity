import Six.MeanDegradeFresh
import Six.MeanDegradePerm
import Six.MeanDegradeVector
import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-! The two unheated pilots together with the actual high signal.
Independence of the extra pilot noises is needed only for these three
quantities, before coupling the Gaussian partners. -/

noncomputable section
namespace Six.MeanDegrade

open MeasureTheory ProbabilityTheory Letters.Channel GaussianInputs Real SyncJoin HeatBlocks
  Comparison FrameBridge PhasePrice
open scoped ENNReal

section Sources
variable {Ω Ξ α β γ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {ν : Measure Ξ} [IsProbabilityMeasure ν]
    {η : Measure α} [IsProbabilityMeasure η] {ρ : Measure β} [IsProbabilityMeasure ρ]
    {U : Ξ → α} {N : Ξ → β} {H : Ω × α → γ}

theorem attach (h : MeasurePreserving (fun z => (U z,N z)) ν (η.prod ρ))
    (hh : Measurable H) :
    MeasurePreserving (fun z => (H (z.1,U z.2),N z.2)) (μ.prod ν)
      (((μ.prod ν).map (fun z => H (z.1,U z.2))).prod ρ) := by
  have hp : MeasurePreserving U ν η := measurePreserving_fst.comp h
  have hu := (MeasurePreserving.id μ).prod hp
  have ha := ((measurePreserving_prodAssoc μ η ρ).symm MeasurableEquiv.prodAssoc).comp
    ((MeasurePreserving.id μ).prod h)
  have he : MeasurePreserving H (μ.prod η) ((μ.prod ν).map (fun z => H (z.1,U z.2))) :=
    ⟨hh,by rw [← hu.map_eq,Measure.map_map hh hu.measurable]; rfl⟩
  exact (he.prod (MeasurePreserving.id ρ)).comp ha

end Sources

variable {a l p r : ℕ} (e : Fin a ⊕ Fin l ≃ Fin p)
    {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ν : Measure Ξ} [IsProbabilityMeasure ν]
    {F : Ω → Space (p+r)} {B : Ξ → Space a × Space l} {W : Ξ → Space r}
    {R : Ξ → Space l × Space a}

def beforePair (F : Ω → Space (p+r)) (B : Ξ → Space a × Space l) (z : Ω × Ξ) :=
  split e (fstMap p r (F z.1)) + B z.2

def alongside (F : Ω → Space (p+r)) (W : Ξ → Space r) (z : Ω × Ξ) :=
  sndMap p r (F z.1) + W z.2

theorem before_meas (hf : Measurable F) (hb : Measurable B) :
    Measurable (beforePair e (p := p) (r := r) F B) :=
  (((split e).measurable.comp ((fstMap p r).continuous.measurable.comp hf)).comp
    measurable_fst).add (hb.comp measurable_snd)

theorem alongside_meas (hf : Measurable F) (hw : Measurable W) :
    Measurable (alongside (p := p) F W) :=
  (((sndMap p r).continuous.measurable.comp hf).comp measurable_fst).add
    (hw.comp measurable_snd)

theorem before_lp (hi : MemLp F 2 μ) (hj : MemLp B 2 ν) :
    MemLp (beforePair e (r := r) F B) 2 (μ.prod ν) := by
  let L := (unstack a l).toContinuousLinearMap.comp
    (perm e).toContinuousLinearEquiv.toContinuousLinearMap
  exact (((hi.continuousLinearMap_comp (fstMap p r)).continuousLinearMap_comp L).comp_fst ν).add
    (hj.comp_snd μ)

local notation "C" => beforePair e (r := r) F B
local notation "Y" => alongside (p := p) F W
local notation "M" => μ.prod ν

theorem independent_pair {ρ : Measure (Space l × Space a)} [IsProbabilityMeasure ρ]
    (hf : Measurable F) (hb : Measurable B) (hw : Measurable W)
    (hr : MeasurePreserving (fun z => ((B z,W z),R z)) ν
      ((ν.map (fun z => (B z,W z))).prod ρ)) :
    MeasurePreserving (fun z => (gather (Prod.fst ∘ C) (Prod.snd ∘ C) Y z,R z.2))
      M (((M).map (gather (Prod.fst ∘ C) (Prod.snd ∘ C) Y)).prod ρ) := by
  let : IsProbabilityMeasure (ν.map (fun z => (B z,W z))) :=
    (Measure.isProbabilityMeasure_map_iff (hb.prodMk hw).aemeasurable).mpr inferInstance
  have hm := before_meas e hf
    (measurable_fst (α := Space a × Space l) (β := Space r))
  have hy := alongside_meas (p := p) hf
    (measurable_snd (α := Space a × Space l) (β := Space r))
  exact attach μ (U := fun z => (B z,W z)) (N := R) hr (gather_meas hm.fst hm.snd hy)

end Six.MeanDegrade
