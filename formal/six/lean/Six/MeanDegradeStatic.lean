import Six.MeanDegradeInput
import Six.MeanDegradeUnscale
import Six.MeanDegradeStopAxes
import Six.RealStopSlots
import Six.RealStopFlow
import Six.SyncJoinRotate

/-! The static signal of the trial is the direct pilot together
with the selected conditional mean. On high axes, the diagonal
factor is the exact reciprocal of the scale used to heat the mean. -/

noncomputable section
namespace Six.MeanDegrade

open MeasureTheory ProbabilityTheory Letters.Channel Real FrameBridge Frames
  Comparison Comparison.TwoRows FrameLabel FrameClean CrossWeak EntranceReal EntranceReal.Stop
  SyncJoin HeatBlocks
open scoped ENNReal Classical RealInnerProductSpace

theorem scale_factor (k : Constants) (v : Reference) (b : Heats) (l : Bool) :
    b.scale (base v l) (interference k v l) = (factor k v b l)⁻¹ := by
  rw [Heats.scale,factor,amplitude_eq,inv_div]
  ring

section Frame
variable {n : ℕ} {P Q : Space n →ₗ[ℝ] Space n} (d : Planes.Decomposition P Q)
    (w : ℝ) (i : Bool) (x : Word n) (k : Constants) (v : Reference) (b : Heats)
local notation "F" => design d w i x v
local notation "R" => frameScale x d w i v k b
local notation "σ" => EntranceReal.Stop.axes d w i x v
local notation "H" => factors (assigned d w i) k v b
local notation "U" => parts d w i
local notation "E" => FrameLabel.direct d w i
local notation "φ" => Fintype.equivFin U

private theorem classify (j : Bool) (x : Bool × Bool)
    (h : (if j then x.1 else x.2) = true) :
    (if (if j then x.swap else x).2 then some (if j then x.swap else x).1 else none) =
      some (decide (x = (true,true))) := by
  obtain ⟨r,s⟩ := x
  cases j <;> cases r <;> cases s <;> first | rfl | contradiction

theorem tag_factor (a : d.Index) (h : a ∈ U) :
    (if Frames.tag d w a = (true,true) then scaleE v b else scaleB k v b) =
      ((H) a)⁻¹ := by
  have hh := (Finset.mem_filter.mp h).2
  have he : assigned d w i a = some (decide (Frames.tag d w a = (true,true))) :=
    classify i (Frames.tag d w a) hh
  rw [factors,RealFlow.extend,he]
  by_cases ht : Frames.tag d w a = (true,true)
  · rw [ite_eq_left ht,decide_eq_true ht]
    exact scale_factor k v b true
  · rw [ite_eq_right ht,decide_eq_false ht]
    exact scale_factor k v b false

theorem frame_reciprocal (l : Fin (F).dimV) :
    (R) l = ((H) ((φ).symm l).val)⁻¹ :=
  tag_factor d w i k v b _ ((φ).symm l).property

theorem static_low (u : Space n) : (σ (inverseRoot E H u)).1 = (σ u).1 := by
  refine Prod.ext ?_ ?_
  · ext l
    rw [axes_left,axes_left,inverseRoot,FineRotation.diag_inner]
    simp [factors,RealFlow.extend,private_none]
  · ext l
    rw [axes_low,axes_low,inverseRoot,FineRotation.diag_inner]
    simp [factors,RealFlow.extend,common_none]

theorem static_high (u : Space n) :
    (σ (inverseRoot E H u)).2 = rootMap (F).basis R (σ u).2 := by
  ext l
  have he (m : ℕ) (q : Fin m → ℝ) (j : Fin m) (z : Space m) :
      rootMap (EuclideanSpace.basisFun (Fin m) ℝ) q z j = √(q j)*z j := by
    simpa only [rootMap,EuclideanSpace.basisFun_inner] using
      FineRotation.diag_inner (EuclideanSpace.basisFun (Fin m) ℝ) (fun i => √(q i)) j z
  refine Eq.trans ?_ (he (F).dimV R l (σ u).2).symm
  erw [frame_reciprocal,Real.sqrt_inv]
  change ⟪E ((φ).symm l).val,inverseRoot E H u⟫ =
    _ * ⟪E ((φ).symm l).val,u⟫
  rw [inverseRoot,FineRotation.diag_inner]

theorem static_components {δ : ℝ} (hv : Valid v δ)
    (A : Space (count d w i) × Space (lowSize d w)) (Y : Space (F).dimV) :
    σ (inverseRoot E H ((σ).symm (A,inverseRoot (F).basis R Y))) = (A,Y) := by
  refine Prod.ext ?_ ?_
  · rw [static_low,MeasurableEquiv.apply_symm_apply]
  · rw [static_high,MeasurableEquiv.apply_symm_apply]
    exact rootMap_inv (F).basis R (fun l => by
      rw [frame_reciprocal]
      exact inv_pos.mpr (factors_pos _ k v b hv _)) Y

end Frame

variable {n : ℕ} {k : Constants} {v : Reference} {t : Scales k v}
    {P Q : Space n →ₗ[ℝ] Space n} {x y : Word n}
    {d : Planes.Decomposition P Q} {w : ℝ} {j : Bool}
    (T : Table t x d w j) (U : Table t y d w (!j)) (b : Heats)

local notation "F" => design d w (!j) y v
local notation "R" => frameScale y d w (!j) v k b
local notation "σ" => EntranceReal.Stop.axes d w (!j) y v
local notation "H" => factors (assigned d w (!j)) k v b
local notation "S" => slots d w (!j)
local notation "X" => input y k F U.s R
local notation "ha" => stop_add d w (!j) y v
local notation "hc" => stop_smul d w (!j) y v

set_option maxHeartbeats 600000 in
theorem stationary_eq {δ : ℝ} (hv : Valid v δ)
    (z : Source y F × T.disclosure.experiment.Ω) :
    σ (stationary (T := T) X σ ha hc H z) =
      (split S (SyncJoin.pilot y k F z.1),PilotCharge.tagMean y k F U.s (z.1.1,z.1.2.1)) := by
  let V := SyncJoin.signal y k F U.s R
  let L := SyncJoin.pilot y k F
  have hh : staticMap S (F).dimV (X z.1) = (split S (L z.1),V z.1) := by
    change (split S (fstMap (F).dimK (F).dimV (stack (L z.1) (V z.1))),
      sndMap (F).dimK (F).dimV (stack (L z.1) (V z.1))) = _
    rw [fst_stack,stack_snd]
  unfold stationary
  erw [hh]
  exact static_components d w (!j) y k v b hv _ _

end Six.MeanDegrade
