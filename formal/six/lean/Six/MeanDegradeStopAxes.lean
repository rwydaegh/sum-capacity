import Six.MeanDegradeSlots
import Six.HotAugment

/-! The terminal diagonal heat in the frame coordinates produces the
weak and low increments used in the initial reading. On the high
coordinates it produces the sum of the two increments of variance d. -/

noncomputable section
namespace Six.MeanDegrade

open MeasureTheory ProbabilityTheory Letters.Channel GaussianInputs Real
  Comparison FrameBridge Frames FrameLabel HeatBlocks Finset
open scoped ENNReal Classical

variable {n : ℕ} {P Q : Space n →ₗ[ℝ] Space n} (d : Planes.Decomposition P Q)
    (w : ℝ) (i : Bool) (x : Word n) (k : Constants) (v : Reference) (b : Heats)
    (S : d.Index → ℝ)

local notation "a" => count d w i
local notation "l₀" => Fintype.card (bothLow d w)
local notation "r" => Fintype.card (parts d w i)
local notation "F" => design d w i x v
local notation "E" => slots d w i
local notation "U" => parts d w i
local notation "e" => FrameLabel.direct d w i
def stopAxes (z : Space n) := (split E ((F).pilot z),(F).part z)
local notation "σ" => stopAxes d w i x v

theorem stop_add (z y : Space n) : σ (z+y) = σ z + σ y := by
  simp only [stopAxes,map_add,Prod.mk_add_mk]
  erw [split_add]

theorem stop_smul (c : ℝ) (z : Space n) : σ (c • z) = c • σ z := by
  unfold stopAxes
  rw [map_smul,map_smul]
  rfl

set_option maxHeartbeats 450000 in
theorem stop_noise (ha : ∀ j, S (pilotSlot d w i j).val = v.g)
    (hl : ∀ j, S (commonSlot d w i j).val = v.g*(1-k.θ))
    (hr : ∀ j ∈ U, S j = 2*b.d) :
    MeasurePreserving σ (gaussian e S)
      (HotAugment.ν (m := a) (n := l₀) (l := r) v.g (v.g*(1-k.θ)) (2*b.d)) := by
  let V := (parts d w i)ᶜ
  let q := fun j => S ((Fintype.equivFin V).symm j).val
  have hp : MeasurePreserving (LowAxes.split e U) (gaussian e S)
      ((LowAxes.block V S).prod (normal r (2*b.d))) :=
    ⟨(LowAxes.split e U).measurable,LowAxes.factor_normal e U S hr⟩
  have h₁ (j : Fin a) : q (E (.inl j)) = v.g := by
    change S ((Fintype.equivFin V).symm (Fintype.equivFin V (pilotSlot d w i j))).val = _
    rw [Equiv.symm_apply_apply,ha]
  have h₂ (j : Fin l₀) : q (E (.inr j)) = v.g*(1-k.θ) := by
    change S ((Fintype.equivFin V).symm (Fintype.equivFin V (commonSlot d w i j))).val = _
    rw [Equiv.symm_apply_apply,hl]
  have h := ((split_normal E q _ _ h₁ h₂).prod (MeasurePreserving.id (normal r (2*b.d)))).comp hp
  exact h

end Six.MeanDegrade
