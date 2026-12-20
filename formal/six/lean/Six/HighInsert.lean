import Six.HighShared
import Six.DirectSimNoise

/-! # Inserting the common high block

The same ordered common coordinates sit in different positions
in the two high observations. The insertion fills all other
coordinates with zero.
-/

noncomputable section
namespace Six.HighShared

open Letters.Channel GaussianInputs MeasureTheory ProbabilityTheory Comparison
  FrameBridge FrameLabel PilotCharge Frames AngleBridge AngleGeometry Finset
open scoped RealInnerProductSpace Classical

variable {n : ℕ} {P Q : Space n →ₗ[ℝ] Space n} (d : Planes.Decomposition P Q)
    (w : ℝ) (j : Bool)

local notation "E" => AngleTerminal.indices d w
local notation "m" => Fintype.card E
local notation "S" => parts d w j
local notation "l" => Fintype.card S
local notation "ι" => idx d w j

theorem image : univ.map ι = FrameCleanRef.shared d w j := by
  apply Finset.eq_of_subset_of_card_le
  · intro i hi
    obtain ⟨a,_,rfl⟩ := mem_map.mp hi
    exact mem d w j a
  · rw [card_map,card_univ,Fintype.card_fin,FrameCleanRef.shared_card,
      AngleTerminal.shared_card]

def inject (z : Space m) : Space l := WithLp.toLp 2
  (fun i => ∑ a : Fin m, if ι a = i then z a else 0)

theorem at_idx (z : Space m) (a : Fin m) : inject d w j z (ι a) = z a := by
  change (∑ b : Fin m, if ι b = ι a then z b else 0) = _
  simp only [EmbeddingLike.apply_eq_iff_eq, sum_ite_eq',mem_univ,ite_true]

theorem outside (z : Space m) {i : Fin l} (hi : i ∉ FrameCleanRef.shared d w j) :
    inject d w j z i = 0 := by
  change (∑ a : Fin m, if ι a = i then z a else 0) = 0
  apply Finset.sum_eq_zero
  intro a _
  have h : ι a ≠ i := fun he => hi (he ▸ mem d w j a)
  exact ite_eq_right h

def insertion : Space m →ₗ[ℝ] Space l where
  toFun := inject d w j
  map_add' x y := by
    ext i
    by_cases h : i ∈ FrameCleanRef.shared d w j
    · rw [← image] at h
      obtain ⟨a,_,rfl⟩ := mem_map.mp h
      simp only [at_idx, PiLp.add_apply]
    · simp only [outside d w j _ h,PiLp.add_apply,zero_add]
  map_smul' c x := by
    ext i
    by_cases h : i ∈ FrameCleanRef.shared d w j
    · rw [← image] at h
      obtain ⟨a,_,rfl⟩ := mem_map.mp h
      simp only [at_idx,PiLp.smul_apply,RingHom.id_apply]
    · simp only [outside d w j _ h,PiLp.smul_apply,smul_zero]

theorem norm_sq (z : Space m) : ‖insertion d w j z‖^2 = ‖z‖^2 := by
  change ‖inject d w j z‖^2 = _
  rw [EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq]
  rw [← sum_subset (subset_univ (FrameCleanRef.shared d w j))
    (fun i _ h => by rw [outside d w j z h]; norm_num),← image, sum_map]
  simp only [at_idx]

end Six.HighShared
