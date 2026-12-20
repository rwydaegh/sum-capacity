import Six.DirectSimTopup
import Six.DirectSimPull

/-! The physical side of the residual coupling has the claimed law.
An arbitrary extension of the two disclosures is allowed. -/
noncomputable section
namespace Six.DirectSim

open MeasureTheory ProbabilityTheory Letters.Channel GaussianInputs Concatenation
  Comparison FrameLabel Frames TerminalRows HeatBlocks HighShared
open scoped Classical

section Attach

variable {Ω A U V B C : Type} [MeasurableSpace Ω] [MeasurableSpace A]
    [MeasurableSpace U] [MeasurableSpace V] [MeasurableSpace B] [MeasurableSpace C]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {α : Measure A} [IsProbabilityMeasure α]
    {ν : Measure U} [IsProbabilityMeasure ν] {β : Measure B} [IsProbabilityMeasure β]
    {κ : Measure C} [IsProbabilityMeasure κ] {η : Measure V} [IsProbabilityMeasure η]
    {M : Ω → A} {Z : Ω → U} {G : Ω → B} {f : B × C → V}

theorem reassemble
    (hm : MeasurePreserving (fun ω => ((M ω,Z ω),G ω)) μ ((α.prod ν).prod β))
    (hf : MeasurePreserving f (β.prod κ) η) :
    MeasurePreserving (fun z : Ω × C => (M z.1,Z z.1,f (G z.1,z.2)))
      (μ.prod κ) (α.prod (ν.prod η)) := by
  have hp := ((MeasurePreserving.id (α.prod ν)).prod hf).comp
    ((measurePreserving_prodAssoc (α.prod ν) β κ).comp (hm.prod (MeasurePreserving.id κ)))
  exact (measurePreserving_prodAssoc α ν η).comp hp

end Attach

variable {n : ℕ} {P Q : Space n →ₗ[ℝ] Space n} (d : Planes.Decomposition P Q)
    (w : ℝ) (j : Bool) (x : Word n) (v : Reference) (k : Constants) (b : Heats)
    {δ a c t r : ℝ}

local notation "S" => weak d w j
local notation "T" => parts d w (!j)
local notation "l" => Fintype.card S
local notation "m" => Fintype.card T
local notation "p" => Fintype.card (lowSet x d w j v)
local notation "q" => Fintype.card (parts d w j)

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {M : Ω → x.I} {Z : Ω → Space n} {J : Ω → Space (Fintype.card (weak d w j))} {W : Ω → Space (Fintype.card (parts d w j))}

theorem actual (hv : Valid v δ) (ha : 0 ≤ a) (hc : 0 ≤ c) (hr : 0 ≤ r) (ht : 0 ≤ t)
    (he : c^2*(v.g*v.r+r) ≤ t)
    (hm : MeasurePreserving (fun ω => ((M ω,Z ω),J ω,W ω)) μ
      ((x.p.dist.prod (normal n k.θ)).prod ((normal l 1).prod (normal q r)))) :
    (μ.prod (topup d w j x v k b c t r)).map (fun z =>
      ((weakSignal d w j (x.X (M z.1)) + J z.1 + z.2.1.1,
        highSignal d w j a c (x.X (M z.1)) + highSignal d w j a 0 (Z z.1) +
          warmNoise d w j c (W z.1) + z.2.1.2),
        lowSignal d w j x v (x.X (M z.1)) + lowSignal d w j x v (Z z.1) + z.2.2)) =
      target d w j x v k b a c t := by
  have hn := reassemble (G := fun ω => (J ω,W ω)) hm (topup_law d w j x v k b hv hc hr ht he)
  have he' : c^2*(v.g*v.r) ≤ t := (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right hr) (sq_nonneg c)).trans he
  have hp := ((MeasurePreserving.id x.p.dist).prod (scaled_noise d w j x v k b ha ht he')).comp hn
  rw [target,← hp.map_eq,Measure.map_map (target_meas d w j x v a c) hp.measurable]
  congr 1
  funext z
  exact Prod.ext (Prod.ext (add_assoc _ _ _) ((add_assoc _ _ _).trans (add_assoc _ _ _)))
    (add_assoc _ _ _)

end Six.DirectSim
