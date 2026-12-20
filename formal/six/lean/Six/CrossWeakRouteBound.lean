import Six.CrossWeakRoute

/-! # Norm of the change of scale on the interfering observation -/

noncomputable section
namespace Six.CrossWeak

open Letters.Channel Finset Frames Comparison DirectSim FrameLabel
open scoped Classical RealInnerProductSpace

variable {ι : Type} [Fintype ι] (S : Finset ι)

theorem get_total (x : Space (Fintype.card S)) :
    (∑ i, get S x i ^ 2) = ‖x‖^2 := by
  rw [← get_sq]
  symm
  exact sum_subset (subset_univ _) (fun i _ hi => by simp [get,hi])

theorem get_le (R : Finset ι) (x : Space (Fintype.card S)) :
    (∑ i ∈ R, get S x i ^ 2) ≤ ‖x‖^2 :=
  (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)).trans_eq
    (get_total S x)

variable {n : ℕ} {P Q : Space n →ₗ[ℝ] Space n}
    (d : Planes.Decomposition P Q) (w : ℝ) (j : Bool)
    (k : Constants) (v : Reference) (b : Heats) {u δ : ℝ}

local notation "B" => weak d w j
local notation "A" => weak d w (!j)
local notation "T" => parts d w (!j)
local notation "U" => parts d w j
local notation "X" => Space (Fintype.card B) × Space (Fintype.card T)
local notation "a" => dA k v b

theorem route_bound (hv : Valid v δ) (hu : u^2 = v.g) (z : X) :
    ‖(route d w j a u z).1‖^2 + ‖(route d w j a u z).2‖^2 ≤
      3 * v.g^2 * ‖z.1‖^2 + 5 * ‖z.2‖^2 := by
  have h₁ : ‖(route d w j a u z).1‖^2 ≤ 4 * ‖z.2‖^2 := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (get_le T A z.2) (by norm_num : (0:ℝ) ≤ 4))
    simp only [route,take_sq,mul_sum,mul_pow]
    refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have hc : c i.1.val ^ 2 ≤ 1 := by linarith only [(s_c i.1.val).2.2,sq_nonneg (s i.1.val)]
    exact (mul_le_of_le_one_right (sq_nonneg _) hc).trans (expansion_bound k v b hv hu)
  have h₂ : ‖(route d w j a u z).2‖^2 ≤ 3 * v.g^2 * ‖z.1‖^2 + ‖z.2‖^2 := by
    refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left (get_le B U z.1)
      (by positivity : 0 ≤ 3 * v.g^2)) (get_le T U z.2))
    simp only [route,take_sq,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    split
    · rw [mul_pow,hu]
      exact (mul_le_of_le_one_left (sq_nonneg _) (by linarith only [hv.hg'] : v.g ≤ 1)).trans
        (le_add_of_nonneg_left (by positivity))
    · rw [mul_pow,mul_pow,hu]
      have h : v.g * a^2 ≤ 3 * v.g^2 := by
        linarith only [mul_le_mul_of_nonneg_left (dA_bound k v b hv) hv.hg.le]
      exact (mul_le_mul_of_nonneg_right h (sq_nonneg _)).trans (le_add_of_nonneg_right
        (sq_nonneg _))
  linarith only [h₁,h₂]

end Six.CrossWeak
