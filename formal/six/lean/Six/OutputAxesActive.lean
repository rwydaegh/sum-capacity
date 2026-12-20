import Six.MeanDegradeSlots
import Six.OutputSecondContinue

/-! The direct pilot's active coordinates in physical block order.
This is also the basis for the noise retained in each active plane. -/

noncomputable section
namespace Six.OutputSecond

open Letters.Channel FrameLabel Frames Comparison PilotCharge MeanDegrade Finset
open scoped Classical RealInnerProductSpace

variable {n : ℕ} (x : Word n) {P Q : Space n →ₗ[ℝ] Space n}
    (d : Planes.Decomposition P Q) (w : ℝ) (j : Bool) (v : Reference)

local notation "D" => design d w j x v
local notation "K" => (parts d w j)ᶜ
local notation "S" => activeSet x d w j v
local notation "I" => Frames.active d w j
local notation "c" => MeanDegrade.count d w j
local notation "e" => EuclideanSpace.basisFun (Fin (PilotCharge.Design.dimK D)) ℝ

private def activeSlot (i : Fin c) : ↥(S) :=
  ⟨slots d w j (.inl i), mem_filter.mpr ⟨mem_univ _,by
    change Frames.tag d w ((Fintype.equivFin ↥(K)).symm
      (Fintype.equivFin ↥(K) (pilotSlot d w j i))).val = (!j,j)
    rw [Equiv.symm_apply_apply,pilot_tag]⟩⟩

private def activeOrder : Fin c ≃ ↥(S) :=
  Equiv.ofBijective (activeSlot x d w j v) (by
    constructor
    · intro a b h
      exact Sum.inl.inj ((slots d w j).injective (congrArg Subtype.val h))
    · rintro ⟨i,hi⟩
      obtain ⟨a,rfl⟩ := (slots d w j).surjective i
      cases a with
      | inl a => exact ⟨a,rfl⟩
      | inr a =>
        have hh := (mem_filter.mp hi).2
        change Frames.tag d w ((Fintype.equivFin ↥(K)).symm
          (Fintype.equivFin ↥(K) (commonSlot d w j a))).val = (!j,j) at hh
        rw [Equiv.symm_apply_apply,common_tag] at hh
        cases j <;> contradiction)

def activeBasis : OrthonormalBasis I ℝ (Space (dimA x d w j v)) :=
  (EuclideanSpace.basisFun (Fin (Fintype.card S)) ℝ).reindex
    (((Fintype.equivFin I).trans (activeOrder x d w j v)).trans (Fintype.equivFin S)).symm

theorem activeBasis_inner (i : I) (z : Space n) :
    ⟪activeBasis x d w j v i,project e S ((D).pilot z)⟫ =
      ⟪FrameLabel.direct d w j (directIndex d w j i),z⟫ := by
  erw [activeBasis,OrthonormalBasis.reindex_apply,EuclideanSpace.basisFun_inner]
  change ⟪e ((Fintype.equivFin S).symm (Fintype.equivFin S
    (activeSlot x d w j v (Fintype.equivFin I i)))).val,(D).pilot z⟫ = _
  rw [Equiv.symm_apply_apply,EuclideanSpace.basisFun_inner]
  change ⟪FrameLabel.direct d w j ((Fintype.equivFin ↥(K)).symm
    (Fintype.equivFin ↥(K) (pilotSlot d w j (Fintype.equivFin I i)))).val,z⟫ = _
  rw [Equiv.symm_apply_apply]
  change ⟪FrameLabel.direct d w j (directIndex d w j
    ((Fintype.equivFin I).symm (Fintype.equivFin I i))),z⟫ = _
  rw [Equiv.symm_apply_apply]

end Six.OutputSecond
