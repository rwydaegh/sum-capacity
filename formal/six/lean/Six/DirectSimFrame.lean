import Six.DirectSimTarget
import Six.DirectSimAxes

/-! The two projections used in the simulation have no component on
the selected pilot axes, even when the remaining axes are rotated. -/

noncomputable section
namespace Six.DirectSim

open MeasureTheory ProbabilityTheory Letters.Channel GaussianInputs Finset Comparison
  FrameLabel Frames TerminalRows PilotCharge
open scoped Classical RealInnerProductSpace

variable {n : ℕ} {P Q : Space n →ₗ[ℝ] Space n} (d : Planes.Decomposition P Q)
    (w : ℝ) (j : Bool) (x : Word n) (v : Reference)

local notation "S" => weak d w j
local notation "T" => parts d w (!j)
local notation "l" => Fintype.card S
local notation "m" => Fintype.card T
local notation "L" => lowSet x d w j v
local notation "U" => Fintype.card ((L)ᶜ : Finset _)
local notation "e" => FrameLabel.direct d w (!j)
local notation "F" => design d w j x v
local notation "f" => terminalAxes x F

theorem weak_disjoint : Disjoint (S) (T) := by
  refine disjoint_left.mpr fun i hi ht => ?_
  have h := (mem_filter.mp hi).2
  have hh := (mem_filter.mp ht).2
  rw [h] at hh
  cases j <;> contradiction

theorem common_low (r : Fin (F).dimK ⊕ Fin (F).dimV) (hr : r ∈ L) :
    ∃ i : d.Index, tag d w i = (false,false) ∧ (f) r = (e) i := by
  rcases r with i|i
  · let z := ((Fintype.equivFin ↥((parts d w j)ᶜ : Finset d.Index)).symm i).val
    have hz : tag d w z = (false,false) := (mem_filter.mp hr).2
    refine ⟨z,hz,?_⟩
    have h : (f) (.inl i) = FrameLabel.direct d w j z := by
      apply ext_inner_right ℝ
      intro y
      rw [terminalAxes_inl]
      rfl
    rw [h]
    have hc := common_axis d w z (by rw [hz])
    generalize z = z' at hc ⊢
    cases j
    · rw [FrameCleanRef.direct_false]
      exact hc.symm
    · rw [Bool.not_true,FrameCleanRef.direct_false]
      exact hc
  · exact False.elim (mem_filter.mp hr).2

theorem outside_low (i : d.Index) (hi : tag d w i ≠ (false,false)) :
    ∀ r ∈ L, ⟪(e) i,(f) r⟫ = 0 := by
  intro r hr
  obtain ⟨a,ha,he⟩ := common_low d w j x v r hr
  rw [he]
  exact (e).orthonormal.2 (fun h => hi (h.symm ▸ ha))

theorem weak_outside : ∀ i ∈ S, ∀ r ∈ L, ⟪(e) i,(f) r⟫ = 0 := by
  intro i hi
  apply outside_low
  rw [(mem_filter.mp hi).2]
  cases j <;> decide

theorem high_outside : ∀ i ∈ T, ∀ r ∈ L, ⟪(e) i,(f) r⟫ = 0 := by
  intro i hi
  apply outside_low
  have hh := (mem_filter.mp hi).2
  intro h
  rw [h] at hh
  cases j <;> contradiction

def changeFrame := recover f L e S T

theorem changeFrame_signal (z : Space n) :
    changeFrame d w j x v (project f (L)ᶜ z) =
      (weakSignal d w j z,project e T z) :=
  recover_signal f L e S T (weak_outside d w j x v) (high_outside d w j x v) z

theorem changeFrame_noise (B : ℝ) :
    MeasurePreserving (changeFrame d w j x v) (normal U B)
      ((normal l B).prod (normal m B)) :=
  recover_noise f L e S T B (weak_outside d w j x v) (high_outside d w j x v)
    (weak_disjoint d w j)

theorem changeFrame_add (z y : Space U) :
    changeFrame d w j x v (z+y) = changeFrame d w j x v z + changeFrame d w j x v y :=
  recover_add f L e S T z y

end Six.DirectSim
