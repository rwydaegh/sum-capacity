import Six.CrossWeakChange
import Six.DirectSimTarget

/-! # The common high axes do not change under the rotation -/

noncomputable section
namespace Six.CrossWeak

open Letters.Channel Finset Frames FrameCov FrameBridge Comparison WeakNoise
  FrameLabel FineRotation Real
open scoped Classical RealInnerProductSpace

variable {n : ℕ} {P Q : Space n →ₗ[ℝ] Space n}
    (d : Planes.Decomposition P Q) (w : ℝ) (j : Bool) (a c₀ : ℝ)

local notation "T" => parts d w (!j)
local notation "S" => DirectSim.weak d w (!j)
local notation "e" => FrameLabel.direct d w (!j)
local notation "f" => FrameLabel.direct d w j
local notation "m" => Fintype.card T
local notation "r" => DirectSim.scale d w j a c₀

def switched (z : Space n) :=
  diag (DirectSim.basis m) r (project f T z)

theorem shared_axes (i : d.Index) (hi : tag d w i = (true,true)) :
    (e) i = (f) i := by
  have hc := common_axis d w i (by rw [hi])
  cases j
  · rw [FrameCleanRef.direct_false]
    exact hc
  · rw [Bool.not_true, FrameCleanRef.direct_false]
    exact hc.symm

private theorem sum_middle (F : d.Index → ℝ) (hf : ∀ i, tag d w i = (true,true) → F i = 0) :
    (∑ i ∈ T, F i) = ∑ i ∈ S, F i := by
  rw [parts,DirectSim.weak,sum_filter,sum_filter]
  refine sum_congr rfl fun i _ => ?_
  by_cases hh : tag d w i = (true,true)
  · simp [hf i hh]
  · generalize tag d w i = p at hh ⊢
    obtain ⟨p,q⟩ := p
    cases p <;> cases q <;> cases j <;> simp_all

theorem middle_distance (z : Space n) :
    ‖DirectSim.highSignal d w j a c₀ z - switched d w j a c₀ z‖^2 =
      a^2 * ‖project e S z - project f S z‖^2 := by
  let F := fun i : d.Index => (⟪(e) i,z⟫ - ⟪(f) i,z⟫)^2
  have hf : ∀ i, tag d w i = (true,true) → F i = 0 := by
    intro i hi
    simp [F,shared_axes d w j i hi]
  have he : ‖project e S z - project f S z‖^2 = ∑ i ∈ S, F i := by
    simpa only [diagonal_one,one_smul,inner_sub_left,F] using
      distance S e f (fun _ => 1) z
  rw [he, ← sum_middle d w j F hf, mul_sum, ← (DirectSim.basis m).sum_sq_inner_right,
    ← (T).sum_attach (fun i => a^2 * F i)]
  rw [← Equiv.sum_comp (Fintype.equivFin T)
    (fun i => ⟪DirectSim.basis m i, DirectSim.highSignal d w j a c₀ z -
      switched d w j a c₀ z⟫^2)]
  refine sum_congr rfl fun i _ => ?_
  change ⟪DirectSim.basis m _, diag (DirectSim.basis m) r (project e T z) -
    diag (DirectSim.basis m) r (project f T z)⟫^2 = _
  rw [inner_sub_right,diag_inner,diag_inner,← mul_sub,mul_pow]
  simp only [DirectSim.basis, EuclideanSpace.basisFun_inner, project, LinearMap.coe_mk,
    AddHom.coe_mk,Equiv.symm_apply_apply,DirectSim.scale,FrameCleanRef.shared,
    mem_filter,mem_univ,true_and]
  by_cases hh : tag d w i.val = (true,true)
  · simp [hh,hf i.val hh,shared_axes d w j i.val hh]
  · simp [hh,F]

end Six.CrossWeak
