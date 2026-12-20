import Six.EntranceRealActive
import Six.RealStopMask
import Six.MeanDegradeLow

/-! The three blocks of the initial center in the coordinates of the
observation. In the shared coordinates neither input contains pilot
noise. In the private active coordinates only the opposite pilot is
present. -/

noncomputable section
namespace Six.EntranceReal.Measured

open MeasureTheory ProbabilityTheory Letters Letters.Channel Letters.Entropy
  Comparison Comparison.TwoRows FrameLabel FrameClean HighShared Finset Real
  MeanDegrade DirectSim FineRotation
open scoped Classical RealInnerProductSpace

variable {n : ℕ} {P Q : Space n →ₗ[ℝ] Space n} (d : Planes.Decomposition P Q)
    (w : ℝ) (j : Bool) (x y : Word n) (v : Reference)

local notation "A" => parts d w (!j)
local notation "S" => FrameCleanRef.shared d w (!j)
local notation "e" => FrameLabel.direct d w (!j)
local notation "Z" => Stop.tags d w (!j)
local notation "F" => FrameLabel.design d w (!j) x v
local notation "G" => FrameLabel.design d w j y v
local notation "r" => Fintype.card A
local notation "c" => MeanDegrade.count d w (!j)
local notation "l" => Fintype.card (bothLow d w)
local notation "σ" => Stop.axes d w (!j) x v

theorem weak_arrange (z : Space n) (i : Fin c) :
    weakMap d w j (weakSignal d w j z) i =
      ⟪e (pilotSlot d w (!j) i).val,z⟫ := by
  let a := (Fintype.equivFin (Frames.active d w (!j))).symm i
  let t := (activeEquiv d w j).symm a
  change ⟪e ((Fintype.equivFin (DirectSim.weak d w j)).symm
    (Fintype.equivFin (DirectSim.weak d w j) t)).val,z⟫ = _
  rw [Equiv.symm_apply_apply]
  cases j <;> rfl

theorem common_arrange (z : Space n) (i : Fin l) :
    lowArrange d w j y v (lowSignal d w j y v z) i =
      ⟪e (commonSlot d w (!j) i).val,z⟫ := by
  rw [low_arrange]
  let a := ((Fintype.equivFin (bothLow d w)).symm i).val
  have ht : Frames.tag d w a = (false,false) := common_tag d w j i
  have he := Frames.common_axis d w a (by rw [ht])
  cases j
  · rw [FrameCleanRef.direct_false]
    exact congrArg (fun u => ⟪u,z⟫) he.symm
  · rw [Bool.not_true,FrameCleanRef.direct_false]
    exact congrArg (fun u => ⟪u,z⟫) he

theorem active_tags (i : Fin r) :
    Z (axis d w (!j) i) = (decide (i ∈ S),true) := by
  have hh := assigned_axis d w (!j) i
  unfold Stop.assigned at hh
  generalize Z (axis d w (!j) i) = tag at hh ⊢
  obtain ⟨p,q⟩ := tag
  cases q
  · contradiction
  · exact Prod.ext (Option.some.inj hh) rfl

theorem mask_first (z : Space n) :
    (F).part (Stop.mask e (Prod.snd ∘ Z) z) = 0 := by
  ext i
  change Fin r at i
  change ⟪e (axis d w (!j) i),Stop.mask e (Prod.snd ∘ Z) z⟫ = 0
  rw [Stop.mask,diag_inner,Function.comp_apply,active_tags,ite_eq_left rfl,zero_mul]

theorem mask_second (z : Space n) :
    (F).part (Stop.mask e (Prod.fst ∘ Z) z) = highSignal d w j 1 0 z := by
  ext i
  change Fin r at i
  change ⟪e (axis d w (!j) i),Stop.mask e (Prod.fst ∘ Z) z⟫ =
    diag (DirectSim.basis r) (DirectSim.scale d w j 1 0)
      (FrameLabel.project e A z) i
  erw [Stop.mask,diag_inner,Function.comp_apply,active_tags,HighShared.diag_apply]
  have he : ⟪e (axis d w (!j) i),z⟫ = FrameLabel.project e A z i := rfl
  rw [he]
  by_cases hi : i ∈ S <;> simp [DirectSim.scale,hi]

def masked (a : ℝ) (X Y R T : Space n) :=
  X + a • Y + Stop.mask e (Prod.snd ∘ Z) R + a • Stop.mask e (Prod.fst ∘ Z) T

theorem private_masked (a : ℝ) (X Y R T : Space n) :
    (σ (masked d w j a X Y R T)).1.1 =
      (σ (X+R)).1.1 + a • weakMap d w j (weakSignal d w j Y) := by
  ext i
  have he : Z (pilotSlot d w (!j) i).val = (true,false) := by
    rw [Stop.tags,pilot_tag]
    cases j <;> rfl
  simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,Stop.axes_left,weak_arrange,
    masked,inner_add_right,real_inner_smul_right,Stop.mask,diag_inner,Function.comp_apply,he,
    Bool.false_eq_true,ite_true,ite_false,zero_mul,one_mul,mul_zero,add_zero]
  ring

theorem low_masked (a : ℝ) (X Y R T : Space n) :
    (σ (masked d w j a X Y R T)).1.2 =
      (σ (X+R)).1.2 + a • lowArrange d w j y v (lowSignal d w j y v (Y+T)) := by
  ext i
  have he : Z (commonSlot d w (!j) i).val = (false,false) := by
    rw [Stop.tags,common_tag]
    cases j <;> rfl
  simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,Stop.axes_low,common_arrange,
    masked,inner_add_right,real_inner_smul_right,Stop.mask,diag_inner,Function.comp_apply,he,
    Bool.false_eq_true,ite_false,one_mul]
  ring

private theorem combine_part {m : ℕ} (a : ℝ) (X Y R T : Space m) :
    X + a • (Y+R) + 0 + a • T = X + a • (Y+T+R) := by
  rw [add_zero,add_assoc,← smul_add,add_right_comm Y R T]

theorem high_masked (a : ℝ) (X Y R T : Space n) :
    (F).part (masked d w j a X Y R T) =
      (show Space r from (F).part X) + a • (highSignal d w j 1 0 (Y+T) + warmNoise d w j 1 ((G).part Y)) := by
  have he : (F).part Y = highSignal d w j 1 1 Y := by
    change FrameLabel.project e A Y = diag (DirectSim.basis r)
      (DirectSim.scale d w j 1 1) (FrameLabel.project e A Y)
    have hh : DirectSim.scale d w j 1 1 = fun _ => 1 := by ext; simp [DirectSim.scale]
    rw [hh,diag_const,one_smul]
  rw [masked,map_add,map_add,map_add,map_smul,map_smul,mask_first,mask_second,he,
    HighShared.single d w j y v,map_add]
  exact combine_part a ((F).part X) (highSignal d w j 1 0 Y)
    (warmNoise d w j 1 ((G).part Y)) (highSignal d w j 1 0 T)

end Six.EntranceReal.Measured
