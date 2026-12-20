import Six.MeanDegradeSlots
import Six.PilotChain

/-! The volume-preserving split into the private pilot, common low
pilot and active coordinates. It uses the same slot permutation as
the first heating of the synchronized comparison. -/

noncomputable section
namespace Six.EntranceReal.Stop

open MeasureTheory Letters.Channel MeanDegrade SyncJoin Comparison FrameLabel WithLp
open scoped Classical RealInnerProductSpace

theorem pack_volume (a l : ℕ) :
    MeasurePreserving (pack a l) (volume.prod volume) volume := by
  let e : WithLp 2 (Space a × Space l) ≃ₗᵢ[ℝ] Space (a+l) :=
    { toLinearEquiv := (WithLp.linearEquiv 2 ℝ _).trans (unstack a l).symm.toLinearEquiv
      norm_map' := by
        intro z
        apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
        rw [prod_norm_sq_eq_of_L2]
        exact stack_sq z.ofLp.1 z.ofLp.2 }
  exact e.measurePreserving.comp (volume_preserving_toLp _ _)

theorem split_volume {a l p : ℕ} (e : Fin a ⊕ Fin l ≃ Fin p) :
    MeasurePreserving (split e) volume (volume.prod volume) :=
  ((pack_volume a l).symm (pack a l)).comp (perm e).measurePreserving

variable {n : ℕ} {P Q : Space n →ₗ[ℝ] Space n} (d : Planes.Decomposition P Q)
    (w : ℝ) (i : Bool) (x : Word n) (v : Reference)

local notation "a" => MeanDegrade.count d w i
local notation "l" => Fintype.card (bothLow d w)
local notation "F" => design d w i x v
local notation "r" => Fintype.card (parts d w i)
local notation "S" => slots d w i

def axes : Space n ≃ᵐ (Space a × Space l) × Space r :=
  ((PilotCharge.coordinates x F).toMeasurableEquiv.trans
    (MeasurableEquiv.toLp 2 _).symm).trans
      ((split S).prodCongr (MeasurableEquiv.refl _))

theorem axes_volume :
    (volume : Measure (Space n)).map (axes d w i x v) =
      (volume.prod volume).prod volume := by
  have hp := (volume_preserving_ofLp _ _).comp (PilotCharge.coordinates x F).measurePreserving
  exact (((split_volume S).prod (MeasurePreserving.id (volume : Measure (Space r)))).comp hp).map_eq

include x v in
theorem axes_dim : (a : ℝ) + l + r = n := by
  have h : a + l + r = n := by
    rw [← pilot_count]
    exact (design d w i x v).dims
  exact_mod_cast h

theorem axes_left (u : Space n) (j : Fin a) :
    (axes d w i x v u).1.1 j = ⟪FrameLabel.direct d w i (pilotSlot d w i j).val,u⟫ := by
  change (split S ((F).pilot u)).1 j = _
  erw [split_left S ((F).pilot u) j]
  change ⟪FrameLabel.direct d w i
    ((Fintype.equivFin ↥((parts d w i)ᶜ : Finset d.Index)).symm
      ((Fintype.equivFin ↥((parts d w i)ᶜ : Finset d.Index)) (pilotSlot d w i j))).val,u⟫ = _
  rw [Equiv.symm_apply_apply]

theorem axes_low (u : Space n) (j : Fin l) :
    (axes d w i x v u).1.2 j = ⟪FrameLabel.direct d w i (commonSlot d w i j).val,u⟫ := by
  change (split S ((F).pilot u)).2 j = _
  erw [split_right S ((F).pilot u) j]
  change ⟪FrameLabel.direct d w i
    ((Fintype.equivFin ↥((parts d w i)ᶜ : Finset d.Index)).symm
      ((Fintype.equivFin ↥((parts d w i)ᶜ : Finset d.Index)) (commonSlot d w i j))).val,u⟫ = _
  rw [Equiv.symm_apply_apply]

end Six.EntranceReal.Stop
