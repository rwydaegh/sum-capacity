import Six.MeanDegradeOrder
import Six.MeanDegradePerm

/-! The two diagonal variances in pilot order. The same permutation
splits the replacement noise and the total reference covariance. -/

noncomputable section
namespace Six.MeanDegrade

open MeasureTheory ProbabilityTheory Letters.Channel GaussianInputs Real FrameBridge Frames
  Comparison FrameLabel Finset SyncJoin HeatBlocks PhasePrice
open scoped Classical

variable {n : ℕ} {P Q : Space n →ₗ[ℝ] Space n} (d : Planes.Decomposition P Q)
    (w : ℝ) (j : Bool) (x : Word n) (k : Constants) (v : Reference) (b : Heats)

local notation "K" => (parts d w j)ᶜ
local notation "m" => Fintype.card (bothLow d w)
abbrev pilotSize := Fintype.card (↥((parts d w j)ᶜ : Finset d.Index))
local notation "p" => pilotSize d w j
local notation "a" => count d w j
local notation "R" => FramePilotRef.powerAt x d w j v (FramePilotRef.power d w j v)

def slots : (Fin a ⊕ Fin m) ≃ Fin p :=
  (pilotOrder d w j).trans (Fintype.equivFin ↥(K))

local notation "S" => slots d w j

theorem private_power (i : Fin a) : (R) (S (.inl i)) = P0 v.g v.s := by
  change FramePilotRef.power d w j v
    ((Fintype.equivFin ↥(K)).symm ((Fintype.equivFin ↥(K)) (pilotSlot d w j i))).val = _
  rw [Equiv.symm_apply_apply,FramePilotRef.power,pilot_tag,ite_eq_left rfl]

theorem common_power (i : Fin m) : (R) (S (.inr i)) = v.p := by
  change FramePilotRef.power d w j v
    ((Fintype.equivFin ↥(K)).symm ((Fintype.equivFin ↥(K)) (commonSlot d w j i))).val = _
  rw [Equiv.symm_apply_apply,FramePilotRef.power,common_tag,ite_eq_right]
  cases j <;> decide

def noises (i : Fin p) := Sum.elim (fun _ => κ k v b) (fun _ => v.g*CL v.p) ((S).symm i)

local notation "g" => noises d w j k v b

theorem noise_a (i : Fin a) : (g) (S (.inl i)) = κ k v b := by
  rw [noises,Equiv.symm_apply_apply]; rfl

theorem noise_l (i : Fin m) : (g) (S (.inr i)) = v.g*CL v.p := by
  rw [noises,Equiv.symm_apply_apply]; rfl

theorem noise_bounds {δ : ℝ} (hv : Valid v δ) (i : Fin p) :
    0 < (g) i ∧ (g) i ≤ max (κ k v b) (v.g*CL v.p) := by
  obtain ⟨i,rfl⟩ := (S).surjective i
  cases i with
  | inl i => rw [noise_a]; exact ⟨κ_pos k v b hv, le_max_left _ _⟩
  | inr i => rw [noise_l]; exact ⟨mul_pos hv.hg (add_pos one_pos hv.hp),le_max_right _ _⟩

theorem private_noise :
    MeasurePreserving (split S) (gaussian (axes p) g)
      ((normal a (κ k v b)).prod (normal m (v.g*CL v.p))) :=
  split_normal S _ _ _ (noise_a d w j k v b) (noise_l d w j k v b)

theorem pilot_ref :
    MeasurePreserving (split S) (gaussian (axes p) (fun i => (R) i + k.θ + (g) i))
      ((normal a (newVariance k v b)).prod (normal m (KL v.g v.p + k.θ))) := by
  apply split_normal
  · intro i
    rw [private_power,noise_a]
    rfl
  · intro i
    rw [common_power,noise_l,KL]
    ring

end Six.MeanDegrade
