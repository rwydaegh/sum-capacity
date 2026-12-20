import Six.EntranceRealMeasured
import Six.HighJoint
import Six.RealStopSlots
import Six.RealFlowRows

/-! Identify the active rows and the common-coordinate insertion in
the matched frame. In particular the order used to compute the
receiver divergence is the one used to reconstruct its observation. -/

noncomputable section
namespace Six.EntranceReal.Measured

open MeasureTheory ProbabilityTheory Letters Letters.Channel Letters.Entropy
  Comparison Comparison.TwoRows FrameLabel FrameClean HighShared Finset Real
open scoped Classical RealInnerProductSpace

variable {n : ℕ} {P Q : Space n →ₗ[ℝ] Space n} (d : Planes.Decomposition P Q)
    (w : ℝ) (i : Bool)

local notation "A" => parts d w i
local notation "S" => FrameCleanRef.shared d w i
local notation "e" => FrameLabel.direct d w i
local notation "E" => Fintype.card (AngleTerminal.indices d w)
local notation "r" => Fintype.card A
local notation "B" => EuclideanSpace.basisFun (Fin r) ℝ
local notation "h" => ResidualProject.order d w i

def axis : Fin r ↪ d.Index :=
  ⟨fun l => ((Fintype.equivFin A).symm l).val,Subtype.val_injective.comp
    (Fintype.equivFin A).symm.injective⟩

theorem axis_mem (l : Fin r) : axis d w i l ∈ A :=
  ((Fintype.equivFin A).symm l).property

private theorem tag_value (j : Bool) (t : Bool × Bool)
    (ht : (if j then t.1 else t.2) = true) :
    (if (if j then t.swap else t).2 then some (if j then t.swap else t).1 else none) =
      some (decide (t = (true,true))) := by
  obtain ⟨p,q⟩ := t
  cases j <;> cases p <;> cases q <;> first | contradiction | rfl

theorem assigned_axis (l : Fin r) :
    Stop.assigned d w i (axis d w i l) = some (decide (l ∈ S)) := by
  let z := axis d w i l
  have ha := (mem_filter.mp (axis_mem d w i l)).2
  have hs : l ∈ S ↔ Frames.tag d w z = (true,true) := by
    exact (mem_filter.trans (and_iff_right (mem_univ l)))
  rw [Stop.assigned,Stop.tags]
  change (if (if i then (Frames.tag d w z).swap else Frames.tag d w z).2
    then some (if i then (Frames.tag d w z).swap else Frames.tag d w z).1 else none) = _
  rw [decide_eq_decide.mpr hs]
  change (if i then (Frames.tag d w z).1 else (Frames.tag d w z).2) = true at ha
  exact tag_value i _ ha

set_option maxHeartbeats 450000 in
theorem active (l : Bool) :
    univ.filter (fun j => Stop.assigned d w i j = some l) =
      (univ.filter (fun j => decide (j ∈ S) = l)).map (axis d w i) := by
  ext j
  constructor
  · intro hj
    have hh := (mem_filter.mp hj).2
    have ht : j ∈ A := by
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      have ht : (Stop.tags d w i j).2 = true := by
        by_contra ht
        rw [Stop.assigned,ite_eq_right ht] at hh
        contradiction
      cases i <;> exact ht
    let a := Fintype.equivFin A ⟨j,ht⟩
    have he : axis d w i a = j := congrArg Subtype.val
      ((Fintype.equivFin A).symm_apply_apply ⟨j,ht⟩)
    exact mem_map.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,Option.some.inj
      ((assigned_axis d w i a).symm.trans (by rw [he,hh]))⟩,he⟩
  · intro hj
    obtain ⟨a,ha,rfl⟩ := mem_map.mp hj
    exact mem_filter.mpr ⟨mem_univ _,by rw [assigned_axis,(mem_filter.mp ha).2]⟩

theorem restrict_eq (z : Space r) :
    ResidualProject.project d w i z = restriction d w i z := by
  ext a
  change ⟪B (h a).val,z⟫ = z (idx d w i a)
  rw [← OrthonormalBasis.repr_apply_apply]
  rfl

theorem pad_eq (z : Space E) :
    Padding.pad B S h z = insertion d w i z := by
  ext j
  by_cases hj : j ∈ S
  · rw [← HighShared.image] at hj
    obtain ⟨a,_,rfl⟩ := mem_map.mp hj
    have hr := congrArg (fun u : Space E => u a) (Padding.read_pad B S h z)
    change ⟪B (h a).val,Padding.pad B S h z⟫ = z a at hr
    rw [← OrthonormalBasis.repr_apply_apply] at hr
    exact hr.trans (HighShared.at_idx d w i z a).symm
  · have hh := Padding.private_zero B S h j hj z
    rw [← OrthonormalBasis.repr_apply_apply] at hh
    exact hh.trans (HighShared.outside d w i z hj).symm

variable (x y : Word n) (v : Reference)

local notation "F" => FrameLabel.design d w i x v
variable (j : Bool)
local notation "G" => FrameLabel.design d w j y v

theorem pad_symbol (l : Fin (G).count) :
    padded x y d w i j v l =
      insertion d w i (restriction d w j ((G).symbol l)) := by
  exact (pad_eq d w i _).trans (congrArg (insertion d w i)
    (restrict_eq d w j ((G).symbol l)))

theorem part_noise (z : Space n) (l : Fin (F).dimV) :
    ⟪e (axis d w i l),z⟫ = ⟪(F).basis l,(F).part z⟫ :=
  (FrameCleanRef.coordinate d w i x v z l).symm

end Six.EntranceReal.Measured
