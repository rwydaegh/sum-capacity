import Six.DirectSimMoment
import Six.HighMask

/-! Complete the weak and shared noises already present on the measured
experiment. The independent warm noise contributes only on the E axes. -/
noncomputable section
namespace Six.DirectSim

open MeasureTheory ProbabilityTheory Letters.Channel GaussianInputs Concatenation
  Comparison FrameLabel Frames TerminalRows HeatBlocks HighShared
open scoped Classical

section Add

variable {l m n p : ℕ} (L : Measure (Space p)) [IsProbabilityMeasure L]
    {U Z : Fin l → ℝ} {V W : Fin m → ℝ}
    {ρ : Measure (Space n)} [IsProbabilityMeasure ρ]
    {f : Space n → Space m}

theorem complete_noise (hf : MeasurePreserving f ρ (gaussian (basis m) V))
    (hU : ∀ i, 0 ≤ U i) (hV : ∀ i, 0 ≤ V i)
    (hz : ∀ i, U i ≤ Z i) (hw : ∀ i, V i ≤ W i) :
    MeasurePreserving (fun z : (Space l × Space n) × (Space l × Space m) × Space p =>
      ((z.1.1 + z.2.1.1, f z.1.2 + z.2.1.2),z.2.2))
      (((gaussian (basis l) U).prod ρ).prod (((gaussian (basis l) (fun i => Z i-U i)).prod
        (gaussian (basis m) (fun i => W i-V i))).prod L))
      (((gaussian (basis l) Z).prod (gaussian (basis m) W)).prod L) := by
  let A := gaussian (basis l) U
  let B := gaussian (basis m) V
  let C := gaussian (basis l) (fun i => Z i-U i)
  let D := gaussian (basis m) (fun i => W i-V i)
  have he := ((MeasurePreserving.id A).prod hf).prod (MeasurePreserving.id (C.prod D))
  have hs := FineBlock.gaussian_add (basis l) U (fun i => Z i-U i) hU
    (fun i => sub_nonneg.mpr (hz i))
  have ht := FineBlock.gaussian_add (basis m) V (fun i => W i-V i) hV
    (fun i => sub_nonneg.mpr (hw i))
  simp only [add_sub_cancel] at hs ht
  have hp := ((hs.prod ht).comp (regroup_law A B C D)).comp he
  exact (hp.prod (MeasurePreserving.id L)).comp
    ((measurePreserving_prodAssoc (A.prod ρ) (C.prod D) L).symm MeasurableEquiv.prodAssoc)

end Add

variable {n : ℕ} {P Q : Space n →ₗ[ℝ] Space n} (d : Planes.Decomposition P Q)
    (w : ℝ) (j : Bool) (x : Word n) (v : Reference) (k : Constants) (b : Heats)
    {δ c t r : ℝ}

local notation "S" => weak d w j
local notation "T" => parts d w (!j)
local notation "l" => Fintype.card S
local notation "m" => Fintype.card T
local notation "p" => Fintype.card (lowSet x d w j v)
local notation "q" => Fintype.card (parts d w j)

def topup (c t r : ℝ) :=
  ((gaussian (basis l) (fun i => weakHeat d w j v k b i - 1)).prod
    (gaussian (basis m) (fun i => highHeat d w j v k 0 c t i - (scale d w j 0 c i)^2*r))).prod
    (normal p (1-k.θ))

instance topup_probability (c t r : ℝ) : IsProbabilityMeasure (topup d w j x v k b c t r) := by
  unfold topup
  infer_instance

def warmNoise (c : ℝ) (z : Space q) :=
  c • insertion d w (!j) (restriction d w j z)

theorem warmNoise_law (hc : 0 ≤ c) (r : ℝ) :
    MeasurePreserving (warmNoise d w j c) (normal q r)
      (gaussian (basis m) (fun i => (scale d w j 0 c i)^2*r)) :=
  (inserted_normal d w j hc r).comp (from_normal d w j r)

theorem topup_law (hv : Valid v δ) (hc : 0 ≤ c) (hr : 0 ≤ r) (ht : 0 ≤ t)
    (he : c^2*(v.g*v.r+r) ≤ t) :
    MeasurePreserving (fun z : (Space l × Space q) × (Space l × Space m) × Space p =>
      ((z.1.1 + z.2.1.1,warmNoise d w j c z.1.2 + z.2.1.2),z.2.2))
      (((normal l 1).prod (normal q r)).prod (topup d w j x v k b c t r))
      ((noises d w j v k b 0 c t).prod (normal p (1-k.θ))) := by
  have hz (i : Fin l) : 1 ≤ weakHeat d w j v k b i :=
    le_trans (by linarith only [b.H_pos,b.D_ge]) (weak_margin v k b d w j hv i)
  have hw (i : Fin m) : (scale d w j 0 c i)^2*r ≤ highHeat d w j v k 0 c t i := by
    unfold scale highHeat
    split
    · linarith only [he]
    · simpa using ht
  rw [← FineBlock.gaussian_const (basis l) 1]
  exact complete_noise (normal p (1-k.θ)) (warmNoise_law d w j hc r)
    (U := fun _ => 1) (fun _ => zero_le_one) (fun _ => mul_nonneg (sq_nonneg _) hr) hz hw

end Six.DirectSim
