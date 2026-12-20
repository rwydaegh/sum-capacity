import Six.CrossWeakAngles
import Six.FrameCleanRef

/-! # The cosine on each matched receiver coordinate -/

noncomputable section
namespace Six.CrossWeak

open Letters.Channel Real Finset Frames FrameCov FrameBridge Comparison WeakNoise Planes
open scoped Classical RealInnerProductSpace

variable {n : ℕ} {P Q : Space n →ₗ[ℝ] Space n}

private theorem sine_plane (d : Planes.Decomposition P Q) (w : ℝ) (i : d.Index)
    (h : (tag d w i).1 ≠ (tag d w i).2) :
    ⟪first d w i, Frames.second d (partner d w i)⟫ = c i.1.val := by
  obtain ⟨⟨b,hb⟩,l⟩ := i
  unfold first Frames.second partner
  rw [d.basis_apply, d.basis_apply]
  cases b with
  | line z hz =>
    change Fin 1 at l
    fin_cases l
    change ⟪z,z⟫ = 1
    exact inner_self_eq_one_of_norm_eq_one hz
  | plane z t r u hu =>
    have hm : ¬u ^ 2 < w := by
      intro hw
      change Fin 2 at l
      erw [tag_plane d w hb l] at h
      simp [hw] at h
    simp only [marked, paired, hm, le_of_not_gt hm, decide_false, decide_true, ↓reduceIte]
    change Fin 2 at l
    fin_cases l
    · rw [real_inner_comm]
      exact matched (.plane z t r u hu) false
    · exact matched (.plane z t r u hu) true

variable (x y : Word n) (k : Constants) (v : Reference)
    (d : Planes.Decomposition (low x v.g) (low y v.g))
    (j : Bool) (i : d.Index)

theorem cosine_eq (hi : i ∈ weakSet x y k v d j) :
    cosine x y k v d j i = c i.1.val := by
  have ht := (mem_filter.mp hi).2
  have h := sine_plane d (width k v.g) i (by rw [ht]; cases j <;> decide)
  cases j
  · change ⟪first d _ i, FrameLabel.direct d _ false i⟫ = _
    rw [FrameCleanRef.direct_false]
    exact h
  · change ⟪FrameLabel.direct d _ false i, first d _ i⟫ = _
    rw [real_inner_comm, FrameCleanRef.direct_false]
    exact h

theorem weight_eq (hi : i ∈ weakSet x y k v d j) :
    weight x y k v d j i = s i.1.val ^ 2 := by
  rw [weight, cosine_eq x y k v d j i hi]
  linarith only [(s_c i.1.val).2.2]

end Six.CrossWeak
