import Six.EntranceRealActive
import Six.RealFlowInsert
import Six.MeanDegradeFlow

/-! Blockwise evaluation of the diagonal noise on the observed path.
The retained readings keep their variance and each active coordinate
is ordered by its position in the part basis. -/

noncomputable section
namespace Six.EntranceReal.Measured

open MeasureTheory ProbabilityTheory Letters.Channel GaussianInputs Real
  Comparison Comparison.TwoRows FrameLabel FrameClean MeanDegrade DirectSim RealFlow
  HeatBlocks FineRotation
open scoped Classical RealInnerProductSpace

variable {n : ℕ} {P Q : Space n →ₗ[ℝ] Space n} (d : Planes.Decomposition P Q)
    (w : ℝ) (i : Bool) (x : Word n) (k : Constants) (v : Reference)
    (b : Heats) (u : ℝ)

local notation "E" => FrameLabel.direct d w i
local notation "G" => design d w i x v
local notation "σ" => Stop.axes d w i x v
local notation "R" => Stop.assigned d w i
local notation "S" => extend R (MeanDegrade.kept d w k v) (variance k v b u)
local notation "r" => Fintype.card (parts d w i)
local notation "J" => FrameCleanRef.shared d w i

theorem inserted (z : Space r) : (G).part (insertHigh d w i z) = z := by
  ext l
  exact inner_insert d w i l z

theorem pilot_insert (X : Space n) (z : Space r) :
    (σ (X + insertHigh d w i z)).1 = (σ X).1 := by
  refine Stop.pilot_eq d w i x v fun t ht => ?_
  rw [inner_add_right,insert_kept d w i t ht,add_zero]

theorem pilot_velocity (X : Space n) (Q : Space n) (β : d.Index → ℝ)
    (hβ : ∀ t, R t = none → β t = 1) :
    (σ (X - Q + diag E β Q)).1 = (σ X).1 := by
  refine Stop.pilot_eq d w i x v fun t ht => ?_
  rw [inner_add_right,inner_sub_right,diag_inner,hβ t ht,one_mul,sub_add_cancel]

theorem heat_axis (l : Fin r) :
    S (axis d w i l) = variance k v b u (decide (l ∈ J)) := by
  simp only [RealFlow.extend,assigned_axis]

theorem part_heat (z : Space n) :
    (G).part (rootMap E S z) =
      rootMap (G).basis (fun l => variance k v b u (decide (l ∈ J))) ((G).part z) := by
  apply (G).basis.repr.injective
  ext l
  rw [OrthonormalBasis.repr_apply_apply,OrthonormalBasis.repr_apply_apply,
    ← part_noise d w i x v]
  change Fin r at l
  erw [rootMap,diag_inner,heat_axis,rootMap,diag_inner]
  refine congrArg₂ (· * ·) ?_ (part_noise d w i x v z l)
  apply congrArg (fun t => √(variance k v b u t))
  exact decide_eq_decide.mpr Iff.rfl

theorem pilot_heat (z : Space n) :
    (σ (rootMap E S z)).1 =
      (√v.g • (σ z).1.1,√(v.g*(1-k.θ)) • (σ z).1.2) := by
  apply Prod.ext
  · ext l
    have hh : S (pilotSlot d w i l).val = v.g := by
      rw [RealFlow.extend,Stop.private_none]
      simp only [MeanDegrade.kept,pilot_tag]
      cases i <;> simp
    simp only [Stop.axes_left,rootMap,diag_inner,hh,PiLp.smul_apply,smul_eq_mul]
  · ext l
    have hh : S (commonSlot d w i l).val = v.g*(1-k.θ) := by
      rw [RealFlow.extend,Stop.common_none]
      simp only [MeanDegrade.kept,common_tag,ite_true]
    simp only [Stop.axes_low,rootMap,diag_inner,hh,PiLp.smul_apply,smul_eq_mul]

theorem axes_add (X Y : Space n) : σ (X+Y) = σ X + σ Y := stop_add d w i x v X Y

end Six.EntranceReal.Measured
