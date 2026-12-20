import Six.CrossWeakMoment

/-!
# Matched receiver axes on the changed planes

The same plane contributes once to each sender's weak block. A common
eigenline contributes zero to any cost that vanishes on identical axes.
-/

noncomputable section
namespace Six.CrossWeak

open Letters.Channel Real Finset Frames FrameCov FrameBridge Comparison WeakNoise Planes
open scoped Classical RealInnerProductSpace

variable {n : ℕ} {P Q : Space n →ₗ[ℝ] Space n}

theorem matched (b : Block P Q) (j : Bool) : ⟪lo b (!j), hi b j⟫ = c b := by
  rw [direct_hi, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
    inner_self_eq_one_of_norm_eq_one (show ‖hi b j‖ = 1 from (b.frame_orthonormal j).1 _), mul_one]
  cases b with
  | line => simp [s]
  | plane a b r t h =>
    have ho : ⟪hi (.plane a b r t h) j, lo (.plane a b r t h) j⟫ = 0 := by
      cases j
      · exact h.orthogonal
      · exact h.swap.orthogonal
    rw [real_inner_comm, ho, mul_zero, sub_zero]

variable (x y : Word n) (k : Constants) (v : Reference)
    (d : Planes.Decomposition (low x v.g) (low y v.g))
    (j : Bool) (a : ℝ) {δ : ℝ}

local notation "w" => width k v.g
local notation "S" => weakSet x y k v d
local notation "E" => axes x y k v d

/-- Order each pair weak axis first, other sender's strong axis second.
The index q can be chosen independently to put both sums on the same set. -/
theorem weak_sum (q : Bool) (f : Space n → Space n → ℝ)
    (hf : ∀ u, ‖u‖ = 1 → f u u = 0) :
    (∑ i ∈ S j, f (E j i) (E (!j) i)) =
      ∑ i ∈ pairs d w q, f (lo i.val.val j) (hi i.val.val (!j)) := by
  have he : (∑ i ∈ S j, f (E j i) (E (!j) i)) =
      ∑ i : active d w (!j), f (lo i.val.val j) (hi i.val.val (!j)) := by
    rw [weakSet,sum_filter]
    cases j
    · have h := active_sum d w true f
      simp only [Bool.not_true, ↓reduceIte] at h
      simp only [axes, FrameLabel.direct, Bool.not_false, Bool.not_true, Bool.false_eq_true,
        ↓reduceIte, OrthonormalBasis.reindex_apply, Equiv.symm_symm]
      exact h
    · have h := active_sum d w false (fun u z => f z u)
      simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte] at h
      simp only [axes, FrameLabel.direct, Bool.not_true, Bool.false_eq_true,
        ↓reduceIte, OrthonormalBasis.reindex_apply, Equiv.symm_symm]
      exact h
  rw [he, ← sum_pairs d w q (fun b => f (lo b.val j) (hi b.val (!j))),
    sum_pairs d w (!j) (fun b => f (lo b.val j) (hi b.val (!j)))]
  symm
  apply sum_subset (subset_univ _)
  intro i _ hn
  have ht := (mem_filter.mp i.property).2
  have hu : ¬paired w i.val.val = true := fun h => hn (mem_filter.mpr ⟨mem_univ _, h⟩)
  generalize i.val.val = b at ht hu ⊢
  cases b with
  | line z hz => exact hf z hz
  | plane => simp [lineType, hu] at ht

/-- The diagonal coefficient C in the common index order of the two frames. -/
def cosine (i : d.Index) : ℝ := ⟪E j i, E (!j) i⟫

def weight (i : d.Index) : ℝ := 1 - cosine x y k v d j i ^ 2

theorem weight_mem (i : d.Index) :
    0 ≤ weight x y k v d j i ∧ weight x y k v d j i ≤ 1 := by
  have hh := abs_real_inner_le_norm (E j i) (E (!j) i)
  rw [(E j).orthonormal.1 i, (E (!j)).orthonormal.1 i, one_mul] at hh
  unfold weight cosine
  exact ⟨sub_nonneg.mpr (by nlinarith only [sq_le_sq.mpr (hh.trans_eq (abs_one.symm))]),
    sub_le_self _ (sq_nonneg _)⟩

theorem weight_sum :
    (∑ i ∈ S j, weight x y k v d j i) = (common x y k v d).B := by
  have h := weak_sum x y k v d j j (fun u z => 1 - ⟪u,z⟫^2)
    (by intro u hu; simp [hu])
  refine h.trans ?_
  change _ = B d w
  rw [B_eq d w j]
  refine sum_congr rfl fun i _ => ?_
  have hm := matched i.val.val (!j)
  rw [Bool.not_not] at hm
  rw [hm]
  linarith only [(s_c i.val.val).2.2]

theorem weighted_power (hv : Valid v δ) (ha : a^2 = v.g) :
    (∑ i ∈ S j, weight x y k v d j i * axisPower (own x y j) (E j i)) ≤
      2 * (v.s+v.g+v.t) * (D x y k v d j a + (common x y k v d).B) := by
  rw [← weight_sum x y k v d j]
  exact weighted_weak x y k v d j a _ hv ha
    (fun i => (weight_mem x y k v d j i).1) (fun i => (weight_mem x y k v d j i).2)

end Six.CrossWeak
