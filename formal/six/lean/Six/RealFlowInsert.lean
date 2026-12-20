import Six.RealFlowRefresh
import Six.RealFlowSplit
import Six.RealFlowActual
import Six.RealStopSlots

/-! The injection of the active block into physical coordinates
vanishes on the retained axes and inverts the block projection. -/

noncomputable section
namespace Six.EntranceReal.RealFlow

open MeasureTheory ProbabilityTheory Letters.Channel Comparison FrameLabel Finset
open scoped Classical RealInnerProductSpace

variable {n : ℕ} {P Q : Space n →ₗ[ℝ] Space n} (d : Planes.Decomposition P Q)
    (w : ℝ) (i : Bool)

local notation "A" => parts d w i
local notation "e" => FrameLabel.direct d w i
local notation "V" => Space (Fintype.card A)
local notation "R" => Stop.assigned d w i
local notation "f" => Fintype.equivFin A

theorem insert_apply (z : V) :
    insertHigh d w i z = ∑ l, z l • (e) ((f).symm l).val := by
  unfold insertHigh
  rw [_root_.sum_apply]
  rfl

theorem inner_insert (r : Fin (Fintype.card A)) (z : V) :
    ⟪e ((f).symm r).val,insertHigh d w i z⟫ = z r := by
  have he (j : Fin (Fintype.card A)) : ((f).symm r).val = ((f).symm j).val ↔ r = j :=
    (Subtype.val_injective.comp (f).symm.injective).eq_iff
  simp only [insert_apply,inner_sum,real_inner_smul_right,(e).inner_eq_ite,he]
  simp

theorem insert_outside (r : d.Index) (hr : r ∉ A) (z : V) :
    ⟪e r,insertHigh d w i z⟫ = 0 := by
  rw [insert_apply,inner_sum]
  refine sum_eq_zero fun j _ => ?_
  have h : r ≠ ((f).symm j).val := by rintro rfl; exact hr ((f).symm j).property
  rw [real_inner_smul_right,(e).inner_eq_ite,ite_eq_right h,mul_zero]

theorem assigned_none (r : d.Index) : (R) r = none ↔ r ∉ A := by
  cases i <;> simp [Stop.assigned,Stop.tags,parts]

theorem insert_kept (r : d.Index) (hr : (R) r = none) (z : V) :
    ⟪e r,insertHigh d w i z⟫ = 0 :=
  insert_outside d w i r ((assigned_none d w i r).mp hr) z

theorem insert_active (r : d.Index) (hr : r ∈ A) (z : V) :
    ⟪e r,insertHigh d w i z⟫ = z ((f) ⟨r,hr⟩) := by
  have hh := inner_insert d w i ((f) ⟨r,hr⟩) z
  rwa [Equiv.symm_apply_apply] at hh

theorem inner_project (r : d.Index) (hr : r ∈ A) (z : Space n) :
    project e A z ((f) ⟨r,hr⟩) = ⟪e r,z⟫ := by
  change ⟪e ((f).symm ((f) ⟨r,hr⟩)).val,z⟫ = _
  rw [Equiv.symm_apply_apply]

theorem restore_active (z : Space n) :
    rest e A z + insertHigh d w i (project e A z) = z := by
  apply (e).repr.injective
  ext r
  simp only [OrthonormalBasis.repr_apply_apply,inner_add_right,rest,FineRotation.diag_inner]
  by_cases hr : r ∈ A
  · rw [ite_eq_left hr,zero_mul,zero_add,insert_active d w i r hr,inner_project d w i r hr]
  · rw [ite_eq_right hr,one_mul,insert_outside d w i r hr,add_zero]

theorem active_project (z : Space n) :
    activePart R e z = insertHigh d w i (project e A z) := by
  apply (e).repr.injective
  ext r
  simp only [OrthonormalBasis.repr_apply_apply]
  cases hr : (R) r with
  | none => rw [kept_inner R e r hr,insert_kept d w i r hr]
  | some l =>
    have hh : r ∈ A := by
      by_contra hn
      rw [(assigned_none d w i r).mpr hn] at hr
      contradiction
    rw [active_inner R e r l hr,insert_active d w i r hh,inner_project d w i r hh]

end Six.EntranceReal.RealFlow
