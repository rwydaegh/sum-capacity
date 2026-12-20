import Six.FrameCleanRef
import Six.HighWarm

/-! # The common high coordinates in the two frames

The order of these coordinates is fixed by the common index set.
Selecting them from the full residual preserves the reference law
and cannot increase the squared displacement.
-/

noncomputable section
namespace Six.HighShared

open Letters.Channel GaussianInputs MeasureTheory ProbabilityTheory Comparison
  FrameBridge FrameLabel PilotCharge Frames AngleBridge AngleGeometry Finset
open scoped RealInnerProductSpace Classical

variable {n : ℕ} {P Q : Space n →ₗ[ℝ] Space n} (d : Planes.Decomposition P Q)
    (w : ℝ) (j : Bool) (x : Word n) (v : Reference)

local notation "F" => design d w j x v
local notation "E" => AngleTerminal.indices d w
local notation "m" => Fintype.card E
local notation "S" => parts d w j
local notation "l" => Fintype.card S

def includeShared : ↥E ↪ ↥S where
  toFun i := ⟨i.val, by
    have hh := (mem_filter.mp i.property).2
    cases j <;> simp [parts,hh]⟩
  inj' := fun _ _ he => Subtype.ext (congrArg (fun u : ↥S => u.val) he)

def idx : Fin m ↪ Fin l :=
  ((Fintype.equivFin E).symm.toEmbedding.trans (includeShared d w j)).trans
    (Fintype.equivFin S).toEmbedding

theorem mem (i : Fin m) : idx d w j i ∈ FrameCleanRef.shared d w j := by
  let a := (Fintype.equivFin E).symm i
  have hh := (mem_filter.mp a.property).2
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  change tag d w ((Fintype.equivFin S).symm ((Fintype.equivFin S)
    (includeShared d w j a))).val = _
  rw [Equiv.symm_apply_apply]
  exact hh

def restriction : Space l →ₗ[ℝ] Space m where
  toFun := AngleBridge.select (idx d w j)
  map_add' x y := by ext; rfl
  map_smul' c y := by ext; rfl

theorem selected (z : Space n) (i : Fin m) :
    restriction d w j ((F).part z) i = ⟪AngleTerminal.shared d w j i,z⟫ := by
  let a := (Fintype.equivFin E).symm i
  change ⟪FrameLabel.direct d w j ((Fintype.equivFin S).symm
    ((Fintype.equivFin S) (includeShared d w j a))).val,z⟫ =
    ⟪AngleTerminal.sharedAxis d w j a.val,z⟫
  rw [Equiv.symm_apply_apply]
  have hh := (mem_filter.mp a.property).2
  have hc := common_axis d w a.val (by rw [hh])
  change ⟪FrameLabel.direct d w j a.val,z⟫ = _
  cases j
  · rw [FrameCleanRef.direct_false]
    exact congrArg (fun u => ⟪u,z⟫) hc.symm
  · exact congrArg (fun u => ⟪u,z⟫) hc

theorem contract (z : Space l) : ‖restriction d w j z‖^2 ≤ ‖z‖^2 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  have he := Finset.sum_le_sum_of_subset_of_nonneg
    (subset_univ (univ.map (idx d w j))) (f := fun i => (z i)^2) (fun _ _ _ => sq_nonneg _)
  rw [sum_map] at he
  exact he

theorem from_standard :
    MeasurePreserving (restriction d w j) (stdGaussian (Space l)) (stdGaussian (Space m)) :=
  AngleBridge.select_normal (idx d w j)

theorem from_normal (r : ℝ) :
    MeasurePreserving (restriction d w j) (normal l r) (normal m r) := by
  refine ⟨(restriction d w j).continuous_of_finiteDimensional.measurable,?_⟩
  have hh := from_standard d w j
  rw [normal,normal,Measure.map_map hh.measurable (by fun_prop),← hh.map_eq,
    Measure.map_map (by fun_prop) hh.measurable]
  congr 1

theorem from_reference (r : ℝ) :
    MeasurePreserving (restriction d w j) (warmRef x F r) (normal m (v.g*v.r+r)) := by
  have hh := from_standard d w j
  refine ⟨hh.measurable,?_⟩
  erw [warmRef,HeatBlocks.gaussian,normal,Measure.map_map hh.measurable (HeatBlocks.rootMap (F).basis (fun i => (F).Q i + r)).continuous.measurable,
    ← hh.map_eq,Measure.map_map (by fun_prop) hh.measurable]
  congr 1
  funext z
  ext i
  let a : Fin (F).dimV := idx d w j i
  have ha : (F).Q a = v.g*v.r := by
    rw [FrameCleanRef.reference]
    exact ite_eq_left (mem d w j i)
  have he (u : Space (F).dimV) : u a = ⟪(F).basis a,u⟫ := by
    rw [← OrthonormalBasis.repr_apply_apply]
    rfl
  change (HeatBlocks.rootMap (F).basis (fun b => (F).Q b+r) z) a =
    Real.sqrt (v.g*v.r+r) * z a
  rw [he,he z, HeatBlocks.rootMap,FineRotation.diag_inner,ha]

end Six.HighShared
