import Six.MeanDegradeLow
import Six.MeanDegradeSlots
import Six.MeanDegradeMarginal
import Six.OutputSecondContinue

/-! The retained axes are common low directions. Index them first by
physical plane, then in the order of the direct pilot. -/

noncomputable section
namespace Six.OutputSecond

open Letters.Channel GaussianInputs FrameLabel Frames TerminalRows Comparison PilotCharge
  MeanDegrade Finset
open scoped Classical RealInnerProductSpace

variable {n : ℕ} (x y : Word n) {P Q : Space n →ₗ[ℝ] Space n}
    (d : Planes.Decomposition P Q) (w : ℝ) (j : Bool) (v : Reference)

local notation "D" => design d w j x v
local notation "K" => (parts d w j)ᶜ
local notation "S" => activeSet x d w j v
local notation "L" => (S)ᶜ
local notation "c" => Fintype.card (bothLow d w)
local notation "e" => EuclideanSpace.basisFun (Fin (PilotCharge.Design.dimK D)) ℝ

private def commonIndex (i : Fin c) : ↥(L) :=
  ⟨slots d w j (.inr i), mem_compl.mpr (by
    intro hi
    have hh := (mem_filter.mp hi).2
    change Frames.tag d w ((Fintype.equivFin ↥(K)).symm
      (Fintype.equivFin ↥(K) (commonSlot d w j i))).val = (!j,j) at hh
    rw [Equiv.symm_apply_apply,common_tag] at hh
    cases j <;> contradiction)⟩

private def commonOrder : Fin c ≃ ↥(L) :=
  Equiv.ofBijective (commonIndex x d w j v) (by
    constructor
    · intro a b h
      exact Sum.inr.inj ((slots d w j).injective (congrArg Subtype.val h))
    · rintro ⟨i,hi⟩
      obtain ⟨a,rfl⟩ := (slots d w j).surjective i
      cases a with
      | inl a =>
        apply False.elim
        apply mem_compl.mp hi
        refine mem_filter.mpr ⟨mem_univ _,?_⟩
        change Frames.tag d w ((Fintype.equivFin ↥(K)).symm
          (Fintype.equivFin ↥(K) (pilotSlot d w j a))).val = (!j,j)
        rw [Equiv.symm_apply_apply,pilot_tag]
      | inr a => exact ⟨a,rfl⟩)

private def commonArrange : Space (dimL x d w j v) ≃ₗᵢ[ℝ] Space c :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
    ((commonOrder x d w j v).trans (Fintype.equivFin ↥(L))).symm

private theorem common_arrange (z : Space n) (i : Fin c) :
    commonArrange x d w j v (project e L ((D).pilot z)) i =
      ⟪FrameLabel.direct d w j (commonSlot d w j i).val,z⟫ := by
  change ⟪e ((Fintype.equivFin ↥(L)).symm (Fintype.equivFin ↥(L)
    (commonIndex x d w j v i))).val,(D).pilot z⟫ = _
  rw [Equiv.symm_apply_apply,EuclideanSpace.basisFun_inner]
  change ⟪FrameLabel.direct d w j ((Fintype.equivFin ↥(K)).symm
    (Fintype.equivFin ↥(K) (commonSlot d w j i))).val,z⟫ = _
  rw [Equiv.symm_apply_apply]

private theorem common_direct (i : Fin c) :
    FrameLabel.direct d w j (commonSlot d w j i).val =
      FrameLabel.direct d w (!j) (commonSlot d w (!j) i).val := by
  let a := (Fintype.equivFin (bothLow d w)).symm i
  have hh := common_axis d w a.val (by rw [(mem_filter.mp a.property).2])
  change FrameLabel.direct d w j a.val = FrameLabel.direct d w (!j) a.val
  cases j <;> simp only [Bool.not_false,Bool.not_true,FrameCleanRef.direct_false] <;>
    simp [FrameLabel.direct,hh]

local notation "A" => lowSet y d w j v
local notation "f" => terminalAxes y (design d w j y v)
local notation "X" => design d w (!j) x v
local notation "b" => EuclideanSpace.basisFun (Fin (PilotCharge.Design.dimK X)) ℝ
local notation "T" => activeSet x d w (!j) v

def lowChange : Space (Fintype.card A) ≃ₗᵢ[ℝ] Space (dimL x d w (!j) v) :=
  (lowArrange d w j y v).trans (commonArrange x d w (!j) v).symm

theorem lowChange_apply (z : Space n) :
    lowChange x y d w j v (project f A z) = project b (T)ᶜ ((X).pilot z) := by
  apply (commonArrange x d w (!j) v).injective
  rw [lowChange,LinearIsometryEquiv.trans_apply,LinearIsometryEquiv.apply_symm_apply]
  ext i
  exact (low_arrange d w j y v z i).trans
    ((congrArg (fun u : Space n => ⟪u,z⟫) (common_direct d w j i)).trans
      (common_arrange x d w (!j) v z i).symm)

theorem lowChange_normal (q : ℝ) :
    (normal (Fintype.card A) q).map (lowChange x y d w j v).toMeasurableEquiv =
      normal (dimL x d w (!j) v) q :=
  (MeanDegrade.normal_map (lowChange x y d w j v) q).map_eq

end Six.OutputSecond
