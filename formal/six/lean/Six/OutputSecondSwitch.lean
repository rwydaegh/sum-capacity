import Six.OutputSecondExperiment
import Six.OutputSecondLabel

/-! Only the joint law of the clean sample and its disclosures is
needed after the direct pilot. Other noises introduced in the
continuation can now be discarded. -/

noncomputable section
namespace Six.OutputSecond
open Letters.Channel GaussianInputs FrameLabel TerminalRows Comparison FrameClean PilotCharge
  MeasureTheory InformationTheory PhasePrice Real ProbabilityTheory
open scoped ENNReal Classical

variable {Ω Ξ Λ Ψ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    [MeasurableSpace Λ] [MeasurableSpace Ψ]
    {n l m r : ℕ} {x y : Word n} {P Q : Space n →ₗ[ℝ] Space n}
    {d : Planes.Decomposition P Q} {w : ℝ} {j : Bool} {v : Reference} (k : Constants)
    (b : Blocks x y d w j v l r m) (a : ℝ)
    (μ : Measure Ω) (σ : Measure Ψ) (ν : Measure Ξ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure σ] [IsProbabilityMeasure ν]
    {I : Ξ → x.I} {N : Ξ → Space l}
    {O : Ω → Space r × Space m} {C : Ω → Λ}
    {O' : Ψ → Space r × Space m} {C' : Ψ → Λ}

local notation "V" => (Space r × Space m) × Λ

private theorem rest_comp (ρ : Measure V) [IsProbabilityMeasure ρ]
    (hd : Draw x ν I N k.θ)
    (h : MeasurePreserving (fun z => (O z,C z)) μ ρ) :
    restEntropy b ρ ν k a I N Prod.fst Prod.snd = restEntropy b μ ν k a I N O C := by
  let L := fun z : (V × Ξ) × Space m =>
    ((b.pilot.lo (I z.1.2) + N z.1.2,z.1.1.2),b.pilot.act (I z.1.2) + z.2)
  let Y := fun z : (V × Ξ) × Space m => b.rest (I z.1.2) + a • z.1.1.1.1
  obtain ⟨hi,hn⟩ := Draw.facts x hd
  have hi' : Measurable (fun z : (V × Ξ) × Space m => I z.1.2) :=
    hi.measurable.comp measurable_fst.snd
  have hl : Measurable L :=
    ((((measurable_of_finite b.pilot.lo).comp hi').add (hn.comp measurable_fst.snd)).prodMk
      measurable_fst.fst.snd).prodMk (((measurable_of_finite b.pilot.act).comp hi').add measurable_snd)
  have hy : Measurable Y :=
    ((measurable_of_finite b.rest).comp hi').add (measurable_fst.fst.fst.fst.const_smul a)
  have hj := (h.prod (MeasurePreserving.id ν)).prod (MeasurePreserving.id (normal m k.θ))
  have h₀ := sideH_comp _ _ v.g hl hy hj
  simpa only [restEntropy,freshH,L,Y,Function.comp_def,Prod.map, id_eq] using h₀

theorem switch_sample (hd : Draw x ν I N k.θ)
    (ho : Measurable O) (hc : Measurable C) (ho' : Measurable O') (hc' : Measurable C')
    (hj : μ.map (fun z => (O z,C z)) = σ.map (fun z => (O' z,C' z))) :
    μ.map O = σ.map O' ∧ mi μ O C = mi σ O' C' ∧
    restEntropy b μ ν k a I N O C = restEntropy b σ ν k a I N O' C' := by
  let ρ := σ.map (fun z => (O' z,C' z))
  let : IsProbabilityMeasure ρ :=
    (Measure.isProbabilityMeasure_map_iff (ho'.prodMk hc').aemeasurable).mpr inferInstance
  have hx := congrArg Measure.fst hj
  have hy := congrArg Measure.snd hj
  rw [Measure.fst_map_prodMk ho hc,Measure.fst_map_prodMk ho' hc'] at hx
  rw [Measure.snd_map_prodMk ho hc,Measure.snd_map_prodMk ho' hc'] at hy
  refine ⟨hx,?_,?_⟩
  · rw [mi,mi,givenD,givenD,hj,hx,hy]
  have h₁ := rest_comp k b a μ ν ρ hd (O := O) (C := C) ⟨ho.prodMk hc,hj⟩
  have h₂ := rest_comp k b a σ ν ρ hd (O := O') (C := C') ⟨ho'.prodMk hc',rfl⟩
  exact h₁.symm.trans h₂

end Six.OutputSecond
