import Six.DirectSimPilot
import Six.DirectSimMoment

/-! Reconstruction with the ambient standard Gaussian from the physical
experiment. The independent noises are ordered as weak, high, low. -/

noncomputable section
namespace Six.DirectSim

open MeasureTheory ProbabilityTheory Letters.Channel GaussianInputs
  Comparison FrameLabel Frames TerminalRows HeatBlocks Real
open scoped Classical

section Rearrange

variable {A B C D : Type} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
  [MeasurableSpace D] (μ : Measure A) (ν : Measure B) (ρ : Measure C) (σ : Measure D)
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]
  [IsProbabilityMeasure σ] {f : A × C × D → C × D} {κ : Measure C} {η : Measure D}
  [IsProbabilityMeasure κ] [IsProbabilityMeasure η]

theorem insert_weak (hf : MeasurePreserving f (μ.prod (ρ.prod σ)) (κ.prod η)) :
    MeasurePreserving (fun z : A × B × C × D => ((z.2.1,(f (z.1,z.2.2)).1),(f (z.1,z.2.2)).2))
      (μ.prod (ν.prod (ρ.prod σ))) ((ν.prod κ).prod η) := by
  have hr : MeasurePreserving (fun z : A × B × C × D => (z.2.1,z.1,z.2.2))
      (μ.prod (ν.prod (ρ.prod σ))) (ν.prod (μ.prod (ρ.prod σ))) :=
    (measurePreserving_prodAssoc ν μ (ρ.prod σ)).comp
      ((Measure.measurePreserving_swap.prod (MeasurePreserving.id (ρ.prod σ))).comp
        ((measurePreserving_prodAssoc μ ν (ρ.prod σ)).symm MeasurableEquiv.prodAssoc))
  exact ((measurePreserving_prodAssoc ν κ η).symm MeasurableEquiv.prodAssoc).comp
    (((MeasurePreserving.id ν).prod hf).comp hr)

end Rearrange

variable {n : ℕ} {P Q : Space n →ₗ[ℝ] Space n} (d : Planes.Decomposition P Q)
    (w : ℝ) (j : Bool) (x : Word n) (v : Reference) (k : Constants) (b : Heats)
    {a c t : ℝ}

local notation "S" => weak d w j
local notation "T" => parts d w (!j)
local notation "l" => Fintype.card S
local notation "m" => Fintype.card T
local notation "p" => Fintype.card (lowSet x d w j v)

def remainderNoise (c t : ℝ) :=
  (gaussian (basis l) (weakHeat d w j v k b)).prod
    ((gaussian (basis m) (highHeat d w j v k 0 c t)).prod (normal p (1-k.θ)))

instance remainder_probability (c t : ℝ) :
    IsProbabilityMeasure (remainderNoise d w j x v k b c t) := by
  unfold remainderNoise
  infer_instance

theorem ambient_noise (ha : 0 ≤ a) (ht : 0 ≤ t) (hc : c^2*(v.g*v.r) ≤ t) :
    MeasurePreserving (fun z : Space n × Space l × Space m × Space p =>
      ((z.2.1, highSignal d w j a 0 (√k.θ • z.1) + z.2.2.1),
        lowSignal d w j x v (√k.θ • z.1) + z.2.2.2))
      ((stdGaussian (Space n)).prod (remainderNoise d w j x v k b c t))
      ((noises d w j v k b a c t).prod (normal p 1)) :=
  insert_weak _ (gaussian (basis l) (weakHeat d w j v k b)) _ _
    (pilot_increment d w j x v k ha ht hc)

theorem ambient_target (ha : 0 ≤ a) (ht : 0 ≤ t) (hc : c^2*(v.g*v.r) ≤ t) :
    target d w j x v k b a c t =
      (x.p.dist.prod ((stdGaussian (Space n)).prod (remainderNoise d w j x v k b c t))).map
        (fun z => ((weakSignal d w j (x.X z.1) + z.2.2.1,
          highSignal d w j a c (x.X z.1) + highSignal d w j a 0 (√k.θ • z.2.1) + z.2.2.2.1),
          lowSignal d w j x v (x.X z.1) + lowSignal d w j x v (√k.θ • z.2.1) + z.2.2.2.2)) := by
  have hp := (MeasurePreserving.id x.p.dist).prod (ambient_noise d w j x v k b ha ht hc)
  rw [target,← hp.map_eq,Measure.map_map (target_meas d w j x v a c) hp.measurable]
  congr 1
  funext z
  exact Prod.ext (Prod.ext rfl (add_assoc _ _ _).symm) (add_assoc _ _ _).symm

end Six.DirectSim
