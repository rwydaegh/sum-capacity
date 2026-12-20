import Six.DirectSimIndex
import Six.HighTilt

/-! # The two readings in a matched plane
The high pilot uses the complementary weak coordinate. The own weak
reading uses the known part of the pilot and a rotated residual.
-/

noncomputable section
namespace Six.HighAngles

open Letters.Channel MeasureTheory ProbabilityTheory Finset Frames AngleGeometry
  AngleBridge DirectSim
open scoped RealInnerProductSpace Classical

variable {n : ℕ} {P Q : Space n →ₗ[ℝ] Space n} (d : Planes.Decomposition P Q)
    (w : ℝ) (j : Bool)
local notation "S" => weak d w j
local notation "I" => active d w (!j)
local notation "F" => FrameLabel.direct d w j
local notation "H" => FrameLabel.direct d w (!j)

theorem other (i : d.Index) (hi : i ∈ S) (hp : paired w i.1.val = true) :
    partner d w i ∈ weak d w (!j) := by
  have ht := (mem_filter.mp hi).2
  obtain ⟨⟨b,hb⟩,k⟩ := i
  cases b with
  | line => contradiction
  | plane a b r c ha =>
    change Fin 2 at k
    have hc : w ≤ c^2 := of_decide_eq_true hp
    erw [tag_plane d w hb k] at ht
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    simp only [partner,hp]
    erw [tag_plane d w hb k.rev]
    cases j <;> fin_cases k <;> simp [not_lt.mpr hc] at ht ⊢

theorem single (i : d.Index) (hi : i ∈ S) (hp : paired w i.1.val ≠ true) :
    s i.1.val = 0 ∧ c i.1.val = 1 ∧ F i = H i := by
  have ha := (mem_filter.mp (weak_geometry d w j i hi).1).2
  have hh : Frames.hi i.1.val (!j) = lo i.1.val j := by
    generalize i.1.val = b at ha hp ⊢
    cases b with
    | line => cases j <;> rfl
    | plane => simp [lineType,hp] at ha
  have he := (weak_geometry d w j i hi).2
  refine ⟨?_,?_,he.1.trans (hh.trans he.2.symm)⟩
  all_goals
    generalize i.1.val = b at ha hp ⊢
    cases b <;> simp_all [lineType,s,c]

theorem pilot_axis (i : d.Index) (hi : i ∈ S) :
    F i = c i.1.val • H i + s i.1.val • H (partner d w i) := by
  by_cases hp : paired w i.1.val = true
  · have hh := (weak_geometry d w (!j) _ (other d w j i hi hp)).2.1
    have he := (weak_geometry d w j i hi).2
    rw [he.1,he.2,hh,Bool.not_not,direct_lo_plane _ hp,add_comm]
    rfl
  · obtain ⟨h₁,h₂,h₃⟩ := single d w j i hi hp
    rw [h₁,h₂,zero_smul,add_zero,one_smul,h₃]

theorem low_axis (i : d.Index) (hi : i ∈ S) :
    H i = c i.1.val • F i - s i.1.val • F (partner d w i) := by
  by_cases hp : paired w i.1.val = true
  · have hh := (weak_geometry d w (!j) _ (other d w j i hi hp)).2.2
    rw [Bool.not_not] at hh
    have he := (weak_geometry d w j i hi).2
    rw [he.2,he.1,hh]
    simpa only [Bool.not_not,partner] using direct_hi i.1.val (!j)
  · obtain ⟨h₁,h₂,h₃⟩ := single d w j i hi hp
    rw [h₁,h₂,zero_smul,sub_zero,one_smul,h₃]

end Six.HighAngles
