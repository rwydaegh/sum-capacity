import Six.DirectSimIndex
import Six.HighMask

/-! The private part of the high reading uses only the pilot coordinates
prescribed by the disclosure. Its other ambient components can be
chosen arbitrarily. -/

noncomputable section
namespace Six.DirectSim

open MeasureTheory ProbabilityTheory Letters.Channel GaussianInputs FrameLabel
  Comparison Frames FrameBridge Finset
open scoped Classical RealInnerProductSpace

variable {n : ℕ} {P Q : Space n →ₗ[ℝ] Space n} (d : Planes.Decomposition P Q)
    (w : ℝ) (j : Bool)
local notation "T" => parts d w (!j)
local notation "m" => Fintype.card T
local notation "e" => FrameLabel.direct d w (!j)

theorem private_invariant (a : ℝ) {z z' : Space n}
    (h : ∀ i, ⟪highAxis d w j i,z⟫ = ⟪highAxis d w j i,z'⟫) :
    highSignal d w j a 0 z = highSignal d w j a 0 z' := by
  ext i
  change FineRotation.diag (basis m) (scale d w j a 0) (project e T z) i =
    FineRotation.diag (basis m) (scale d w j a 0) (project e T z') i
  rw [HighShared.diag_apply,HighShared.diag_apply]
  by_cases hi : i ∈ FrameCleanRef.shared d w (!j)
  · simp only [scale,ite_eq_left hi,zero_mul]
  have hm := mem_compl.mpr hi
  rw [FrameCleanRef.shared_compl] at hm
  let r := (Fintype.equivFin T).symm i
  have hr : r.val ∈ weak d w (!j) := mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hm).2⟩
  have hh := weak_geometry d w (!j) r.val hr
  rw [Bool.not_not] at hh
  have ha := h ⟨r.val.1,hh.1⟩
  change _ * ⟪(e) r.val,z⟫ = _ * ⟪(e) r.val,z'⟫
  rw [hh.2.1]
  exact congrArg ((scale d w j a 0 i) * ·) ha

end Six.DirectSim
