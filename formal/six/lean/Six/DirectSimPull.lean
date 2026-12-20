import Six.DirectSimAmbient

/-! Pull back the physical pilot through a joint law of the message
and its ambient noise. The residual noise is ordered as ((B,A/E),L). -/

noncomputable section
namespace Six.DirectSim

open MeasureTheory ProbabilityTheory Letters.Channel GaussianInputs
  Comparison FrameLabel Frames TerminalRows HeatBlocks Real
open scoped Classical

section Attach

variable {Ω A B C : Type} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ρ : Measure A} {ν : Measure B} [IsProbabilityMeasure ν]
    (η : Measure C) [IsProbabilityMeasure η] {X : Ω → A} {Y : Ω → B}

theorem attach (h : MeasurePreserving (fun ω => (X ω,Y ω)) μ (ρ.prod ν)) :
    MeasurePreserving (fun z : Ω × C => (X z.1,Y z.1,z.2)) (μ.prod η) (ρ.prod (ν.prod η)) :=
  (measurePreserving_prodAssoc ρ ν η).comp (h.prod (MeasurePreserving.id η))

end Attach

variable {n : ℕ} {P Q : Space n →ₗ[ℝ] Space n} (d : Planes.Decomposition P Q)
    (w : ℝ) (j : Bool) (x : Word n) (v : Reference) (k : Constants) (b : Heats)
    {a c t : ℝ}

local notation "S" => weak d w j
local notation "T" => parts d w (!j)
local notation "l" => Fintype.card S
local notation "m" => Fintype.card T
local notation "p" => Fintype.card (lowSet x d w j v)
local notation "R" => Measure.prod (noises d w j v k b 0 c t) (normal p (1-k.θ))

theorem scaled_noise (ha : 0 ≤ a) (ht : 0 ≤ t) (hc : c^2*(v.g*v.r) ≤ t) :
    MeasurePreserving (fun z : Space n × (Space l × Space m) × Space p =>
      ((z.2.1.1, highSignal d w j a 0 z.1 + z.2.1.2),lowSignal d w j x v z.1 + z.2.2))
      ((normal n k.θ).prod R) ((noises d w j v k b a c t).prod (normal p 1)) := by
  let G := gaussian (basis l) (weakHeat d w j v k b)
  let H := gaussian (basis m) (highHeat d w j v k 0 c t)
  have hp := (show MeasurePreserving (fun z => √k.θ • z) (stdGaussian (Space n)) (normal n k.θ)
    from ⟨measurable_id.const_smul (√k.θ),rfl⟩).prod
      ((measurePreserving_prodAssoc G H (normal p (1-k.θ))).symm MeasurableEquiv.prodAssoc)
  have hm := (highSignal d w j a 0).continuous_of_finiteDimensional.measurable
  have hn := (lowSignal d w j x v).continuous_of_finiteDimensional.measurable
  have hf : Measurable (fun z : Space n × (Space l × Space m) × Space p =>
      ((z.2.1.1, highSignal d w j a 0 z.1 + z.2.1.2),lowSignal d w j x v z.1 + z.2.2)) :=
    (measurable_snd.fst.fst.prodMk ((hm.comp measurable_fst).add measurable_snd.fst.snd)).prodMk
      ((hn.comp measurable_fst).add measurable_snd.snd)
  refine ⟨hf,?_⟩
  change ((normal n k.θ).prod ((G.prod H).prod (normal p (1-k.θ)))).map _ = _
  rw [← hp.map_eq,Measure.map_map hf hp.measurable]
  exact (ambient_noise d w j x v k b ha ht hc).map_eq

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {M : Ω → x.I} {Z : Ω → Space n}

theorem pull_target (ha : 0 ≤ a) (ht : 0 ≤ t) (hc : c^2*(v.g*v.r) ≤ t)
    (hp : MeasurePreserving (fun ω => (M ω,Z ω)) μ (x.p.dist.prod (normal n k.θ))) :
    (μ.prod R).map (fun z =>
      ((weakSignal d w j (x.X (M z.1)) + z.2.1.1,
        highSignal d w j a c (x.X (M z.1)) + highSignal d w j a 0 (Z z.1) + z.2.1.2),
        lowSignal d w j x v (x.X (M z.1)) + lowSignal d w j x v (Z z.1) + z.2.2)) =
      target d w j x v k b a c t := by
  have hh := ((MeasurePreserving.id x.p.dist).prod (scaled_noise d w j x v k b ha ht hc)).comp
    (attach (R) hp)
  rw [target,← hh.map_eq,Measure.map_map (target_meas d w j x v a c) hh.measurable]
  congr 1
  funext z
  exact Prod.ext (Prod.ext rfl (add_assoc _ _ _)) (add_assoc _ _ _)

end Six.DirectSim
