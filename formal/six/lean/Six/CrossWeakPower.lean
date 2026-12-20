import Six.CrossWeakAngles

/-! # The unscaled costs in the two crossed blocks -/

noncomputable section
namespace Six.CrossWeak

open Letters.Channel Real Finset Frames FrameCov FrameBridge Comparison WeakNoise Planes
open scoped Classical RealInnerProductSpace

variable {n : ℕ} (x y : Word n) (k : Constants) (v : Reference)
    (d : Planes.Decomposition (low x v.g) (low y v.g))
    (j : Bool) (a : ℝ) {δ : ℝ}

local notation "w" => width k v.g
local notation "S" => weakSet x y k v d
local notation "E" => axes x y k v d
local notation "X" => own x y j

/-- The first block loses exactly the sine-weighted weak power. -/
theorem first_power :
    (∑ i ∈ S (!j), axisPower X (E (!j) i - cosine x y k v d (!j) i • E j i)) =
    ∑ i ∈ S j, weight x y k v d j i * axisPower X (E j i) := by
  have ha := weak_sum x y k v d (!j) j
    (fun u z => axisPower X (u - ⟪u,z⟫ • z)) (by
      intro u hu
      rw [inner_self_eq_one_of_norm_eq_one hu, one_smul, sub_self]
      simp [axisPower])
  have hb := weak_sum x y k v d j j
    (fun u z => (1 - ⟪u,z⟫^2) * axisPower X u) (by intro u hu; simp [hu])
  simp only [Bool.not_not] at ha
  unfold weight cosine
  simp only [Bool.not_not]
  rw [ha,hb]
  refine sum_congr rfl fun i _ => ?_
  have hm := matched i.val.val (!j)
  rw [Bool.not_not] at hm
  rw [hm, matched, direct_hi, sub_right_comm, sub_self, zero_sub,
    show 1 - c i.val.val ^ 2 = s i.val.val ^ 2 by linarith only [(s_c i.val.val).2.2]]
  simp only [axisPower, map_neg, map_smul, inner_neg_left, inner_neg_right,
    real_inner_smul_left, real_inner_smul_right]
  ring

/-- Squared Frobenius cost of subtracting the weak axes themselves
from the other sender's matched strong axes. -/
theorem second_frobenius :
    (∑ i ∈ S j, ‖E (!j) i - E j i‖ ^ 2) ≤ 2 * (common x y k v d).B := by
  rw [weak_sum x y k v d j j (fun u z => ‖z-u‖^2) (by intros; simp)]
  change _ ≤ 2 * B d w
  rw [B_eq d w j, mul_sum]
  refine sum_le_sum fun i _ => ?_
  have hm := matched i.val.val (!j)
  rw [Bool.not_not] at hm
  have hn : ‖hi i.val.val (!j)‖ = 1 := (i.val.val.frame_orthonormal (!j)).1 _
  have hl : ‖lo i.val.val j‖ = 1 := (i.val.val.frame_orthonormal j).1 _
  rw [norm_sub_sq_real, hn, hl, real_inner_comm, hm]
  obtain ⟨_,hc,he⟩ := s_c i.val.val
  have hc' : c i.val.val ≤ 1 := by nlinarith only [he, sq_nonneg (s i.val.val)]
  nlinarith only [he, mul_le_mul_of_nonneg_left hc' hc.le]

theorem second_power {κ : ℝ} (hg : 0 ≤ v.g) (hκ : 0 ≤ κ) (hc : Capped v.g κ x y) :
    v.g * (∑ i ∈ S j, axisPower X (E (!j) i - E j i)) ≤
      2 * κ * (common x y k v d).B := by
  have hs (z : Space n) : v.g * axisPower X z ≤ κ * ‖z‖^2 := by
    rw [axisPower, ← sigma_inner]
    cases j
    · exact sigma_le x y v.g hg hc z
    · exact sigma_le_right x y v.g hg hc z
  rw [show 2 * κ * (common x y k v d).B = κ * (2 * (common x y k v d).B) by ring]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (second_frobenius x y k v d j) hκ)
  rw [mul_sum, mul_sum]
  exact sum_le_sum fun i _ => hs _

end Six.CrossWeak
