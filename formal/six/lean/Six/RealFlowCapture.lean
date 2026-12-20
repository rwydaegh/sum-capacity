import Six.RealFlowPilot
import Six.RealFlowInsert

/-! Write the retained observation and the remaining translation in
the order used for the terminal comparison. -/

noncomputable section
namespace Six.EntranceReal.RealFlow

open MeasureTheory ProbabilityTheory Letters.Channel Real FrameBridge Frames
  Comparison Comparison.TwoRows FrameLabel Finset FrameClean MeanDegrade HeatBlocks
open scoped ENNReal Classical RealInnerProductSpace

variable {n : ℕ} {P Q : Space n →ₗ[ℝ] Space n} (d : Planes.Decomposition P Q)
    (w : ℝ) (j : Bool) (x : Word n) (k : Constants) (v : Reference) (b : Heats)
    (u : ℝ)

local notation "σ" => Stop.axes d w (!j) x v
local notation "R" => Stop.assigned d w (!j)
local notation "E" => FrameLabel.direct d w (!j)
local notation "G" => design d w (!j) x v
local notation "K" => parts d w (!j)
local notation "β" => extend R (fun _ => 1) (amp k v b u)
local notation "H" => extend R (kept d w k v) (target k v b u)

theorem rest_axes (z : Space n) :
    σ (rest E K z) = ((σ z).1,0) := by
  refine Prod.ext ?_ ?_
  · refine Stop.pilot_eq d w (!j) x v ?_
    intro r hr
    rw [rest,FineRotation.diag_inner,ite_eq_right ((assigned_none d w (!j) r).mp hr),one_mul]
  · have hh := congrArg Prod.snd (LowAxes.split_mask E K z)
    exact hh

theorem diag_part (q : Space n) :
    FrameLabel.project E K (FineRotation.diag E β (activePart R E q)) =
      FrameLabel.project E K (FineRotation.diag E β q) := by
  ext r
  let i := (Fintype.equivFin K).symm r
  change ⟪E i.val,FineRotation.diag E β _⟫ = ⟪E i.val,FineRotation.diag E β _⟫
  rw [FineRotation.diag_inner,FineRotation.diag_inner,active_project,
    insert_active d w (!j) i.val i.property,inner_project d w (!j) i.val i.property]

theorem capture (y q z : Space n) :
    σ (y + FineRotation.diag E β q + rest E K (rootMap E H z)) =
      ((σ y).1 + ((σ q).1 + (√v.g • (σ z).1.1,√(v.g*(1-k.θ)) • (σ z).1.2)),
        (σ y).2 + FrameLabel.project E K (FineRotation.diag E β (activePart R E q))) := by
  have ha (r t : Space n) : σ (r+t) = σ r + σ t := stop_add d w (!j) x v r t
  rw [ha,ha,rest_axes,diag_part]
  refine Prod.ext ?_ ?_
  · simp only [Prod.fst_add,pilot_diag,pilot_noise,add_assoc]
  · simp only [Prod.snd_add,add_zero]
    rfl

end Six.EntranceReal.RealFlow
