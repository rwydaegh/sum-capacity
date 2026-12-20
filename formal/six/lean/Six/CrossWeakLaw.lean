import Six.CrossWeakRead
import Six.CrossWeakReceiver

/-! # The initial observation is a reading of the physical receiver -/

noncomputable section
namespace Six.CrossWeak

open MeasureTheory ProbabilityTheory Letters.Channel GaussianInputs FrameLabel DirectSim
  Comparison Frames FrameCov FrameBridge HeatBlocks WeakNoise
open scoped Classical RealInnerProductSpace

variable {n : ℕ} (x y : Word n) (k : Constants) (v : Reference) (b : Heats)
    (d : Planes.Decomposition (low x v.g) (low y v.g))
    (j : Bool) (a : ℝ) {δ : ℝ}

local notation "w" => width k v.g
local notation "S" => weakSet x y k v d j
local notation "T" => parts d w (!j)
local notation "m" => Fintype.card T
local notation "l" => Fintype.card S
local notation "X" => own x y j
local notation "Y" => other x y j
local notation "Z" => weakSignal d w j
local notation "W" => highSignal d w j (dA k v b) (dE v b)
local notation "L" => normal l (VB k v b)
local notation "N" => gaussian (DirectSim.basis m) (totalHeat d w j k v b)
local notation "F" => rescale d w j k v b
local notation "R" => supplement d w j k v b

/-- Add independent diagonal noises of total variances V_B and (V_A,V_E)
to the two signed sums in the actual frame. -/
def startLaw :=
  pair ((X).p.dist.prod (Y).p.dist)
    (fun z => Z ((X).X z.1) + a • Z ((Y).X z.2))
    (fun z => W ((X).X z.1) + a • W ((Y).X z.2)) L N

theorem startLaw_eq (hv : Valid v δ) (hf : Fits b v.g) :
    startLaw x y k v b d j a =
      WeakNoise.read (received x y k v d j a) R (processHigh d w j k v b)
        (extra v (WeakNoise.variance k v b)) := by
  let z := fun u : (X).I × (Y).I => (X).X u.1 + a • (Y).X u.2
  let Y' := fun u => project (axes x y k v d j) (Sᶜ) (z u)
  have he := extra_le k v b hv
  have hr : 0 ≤ extra v (WeakNoise.variance k v b) := by linarith only [he,b.D_ge,b.H_pos]
  have h := read_pair ((X).p.dist.prod (Y).p.dist) (fun u => Z (z u)) Y'
    (normal (Fintype.card (Sᶜ : Finset d.Index)) v.g) R N
    (measurable_of_finite _) (measurable_of_finite _) (rescale_meas d w j k v b)
    (rescale_add d w j k v b) hv.hg.le hr (processHigh_noise d w j k v b hv hf)
  have hh : F ∘ Y' = fun u => W (z u) := funext fun _ => rescale_signal d w j k v b _
  erw [hh,show v.g + extra v (WeakNoise.variance k v b) = VB k v b by unfold extra VB; ring] at h
  rw [received,output_pair]
  refine Eq.trans ?_ h.symm
  unfold startLaw z
  simp only [map_add,map_smul]
  rfl

end Six.CrossWeak
