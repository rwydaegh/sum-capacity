import Six.MeanDegradeOrder
import Six.MeanDegradePerm
import Six.ResidualProject

/-! The retained direct part contains the opposite sender's high
coordinates and the shared reading. The shared coordinates agree
in both frames, including marked planes. -/

noncomputable section
namespace Six.OutputSecond

open Letters.Channel FrameLabel Frames Comparison PilotCharge MeanDegrade Finset
  GaussianInputs MeasureTheory ProbabilityTheory SyncJoin
open scoped Classical RealInnerProductSpace

variable {n : ℕ} (x y : Word n) {P Q : Space n →ₗ[ℝ] Space n}
    (d : Planes.Decomposition P Q) (w : ℝ) (j : Bool) (v : Reference)

local notation "D" => design d w j x v
local notation "U" => parts d w j
local notation "I" => Frames.active d w (!j)
local notation "m" => Fintype.card U
local notation "p" => MeanDegrade.count d w (!j)
local notation "q" => Fintype.card (AngleTerminal.indices d w)

def partSlots : Fin p ⊕ Fin q ≃ Fin m :=
  ((Equiv.sumCongr (Fintype.equivFin I).symm (Equiv.refl _)).trans
    (partOrder d w j)).trans (Fintype.equivFin U)

def partSplit : Space m ≃ᵐ Space p × Space q :=
  MeanDegrade.split (partSlots d w j)

theorem partSplit_left (z : Space n) (i : I) :
    (partSplit d w j ((D).part z)).1 (Fintype.equivFin I i) =
      ⟪FrameBridge.highAxis d w (!j) i,z⟫ := by
  erw [partSplit,split_left]
  change ⟪FrameLabel.direct d w j ((Fintype.equivFin U).symm (Fintype.equivFin U
    (highSlot d w j ((Fintype.equivFin I).symm (Fintype.equivFin I i))))).val,z⟫ = _
  rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  have hi : highIndex d w j i ∈ DirectSim.weak d w j :=
    mem_filter.mpr ⟨mem_univ _,high_index_tag d w j i⟩
  change ⟪FrameLabel.direct d w j (highIndex d w j i),z⟫ = _
  rw [(DirectSim.weak_geometry d w j _ hi).2.1,high_index_block]
  rfl

theorem partSplit_right (z : Space m) :
    (partSplit d w j z).2 = ResidualProject.project d w j z := by
  ext i
  rw [partSplit,split_right]
  change _ = ⟪EuclideanSpace.basisFun (Fin m) ℝ (ResidualProject.order d w j i).val,z⟫
  rw [EuclideanSpace.basisFun_inner]
  rfl

theorem shared_same (z : Space n) :
    ResidualProject.project d w (!j) ((design d w (!j) x v).part z) =
      ResidualProject.project d w j ((design d w j y v).part z) := by
  rw [ResidualProject.project_part,ResidualProject.project_part]
  ext i
  let a := (Fintype.equivFin (AngleTerminal.indices d w)).symm i
  have hh := common_axis d w a.val (by rw [(mem_filter.mp a.property).2])
  change ⟪AngleTerminal.sharedAxis d w (!j) a.val,z⟫ =
    ⟪AngleTerminal.sharedAxis d w j a.val,z⟫
  cases j <;> simp [AngleTerminal.sharedAxis,hh]

local notation "V" => parts d w (!j)
local notation "r" => Fintype.card V
local notation "a" => MeanDegrade.count d w j
local notation "J" => Frames.active d w j
local notation "X" => design d w (!j) x v

def restSlots : Fin a ⊕ Fin q ≃ Fin r := by
  cases j
  · exact partSlots d w true
  · exact partSlots d w false

def restSplit : Space r ≃ᵐ Space a × Space q :=
  MeanDegrade.split (restSlots d w j)

local notation "F" => restSplit d w j

theorem restSplit_left (z : Space n) (i : J) :
    ((F) ((X).part z)).1 (Fintype.equivFin J i) =
      ⟪FrameBridge.highAxis d w j i,z⟫ := by
  cases j
  · exact partSplit_left x d w true v z i
  · exact partSplit_left x d w false v z i

theorem restSplit_right (z : Space r) :
    ((F) z).2 = ResidualProject.project d w (!j) z := by
  cases j
  · exact partSplit_right d w true z
  · exact partSplit_right d w false z

theorem restSplit_shared (z : Space n) :
    ((F) ((X).part z)).2 = ResidualProject.project d w j ((design d w j y v).part z) :=
  (restSplit_right d w j _).trans (shared_same x y d w j v z)

theorem restSplit_size : r = a+q := by
  rw [part_count,Bool.not_not]

theorem restSplit_std :
    MeasurePreserving F (stdGaussian (Space r))
      ((stdGaussian (Space a)).prod (stdGaussian (Space q))) :=
  split_std (restSlots d w j)

theorem restSplit_normal (t : ℝ) :
    (normal r t).map F = (normal a t).prod (normal q t) := by
  have h := split_normal (restSlots d w j) (fun _ => t) t t
    (fun _ => rfl) (fun _ => rfl)
  rw [FineBlock.gaussian_const] at h
  exact h.map_eq

theorem restSplit_add (z y' : Space r) :
    (F) (z + y') = (F) z + (F) y' := split_add (restSlots d w j) z y'

theorem restSplit_smul (t : ℝ) (z : Space r) :
    (F) (t • z) = t • (F) z := by
  let E := perm (restSlots d w j)
  change unstack a q (E (t • z)) = t • unstack a q (E z)
  rw [map_smul,map_smul]

theorem restSplit_norm (z : Space r) :
    ‖((F) z).1‖^2 + ‖((F) z).2‖^2 = ‖z‖^2 := by
  let E := perm (restSlots d w j)
  rw [← stack_sq]
  change ‖(unstack a q).symm (unstack a q (E z))‖^2 = _
  rw [ContinuousLinearEquiv.symm_apply_apply,LinearIsometryEquiv.norm_map]

end Six.OutputSecond
