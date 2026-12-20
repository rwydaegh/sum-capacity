import Six.CrossWeakPower
import Six.CrossWeakVector
import Six.CrossWeakScales

/-!
# Changing the interfering word in the other receiver's frame

The sender index j is that of the interferer. The signed gains in the
two receivers may differ. The divergence is measured at j's own receiver.
-/

noncomputable section
namespace Six.CrossWeak

open Letters.Channel Real Finset Frames FrameCov FrameBridge Comparison WeakNoise
  MeasureTheory TerminalRows
open scoped Classical RealInnerProductSpace

variable {n : ℕ} (x y : Word n) (k : Constants) (v : Reference) (b : Heats)
    (d : Planes.Decomposition (low x v.g) (low y v.g))
    (j : Bool) (a u : ℝ) {δ : ℝ}

local notation "S" => weakSet x y k v d
local notation "E" => axes x y k v d
local notation "X" => own x y j
local notation "f" => common x y k v d
local notation "p" => FrameLabel.project
local notation "A" => dA k v b

def C := diagonal (S (!j)) (cosine x y k v d (!j))

theorem C_bound (z : Space (Fintype.card (S (!j)))) : ‖C x y k v d j z‖^2 ≤ ‖z‖^2 :=
  diagonal_bound _ _ (fun i _ =>
    sub_nonneg.mp (weight_mem x y k v d (!j) i).1) z

def oldFirst (m : (X).I) := u • p (E (!j)) (S (!j)) ((X).X m)
def newFirst (m : (X).I) := u • C x y k v d j (p (E j) (S (!j)) ((X).X m))
def oldMiddle (m : (X).I) := (u * A) • p (E (!j)) (S j) ((X).X m)
def newMiddle (m : (X).I) := (u * A) • p (E j) (S j) ((X).X m)

local notation "F₀" => oldFirst x y k v d j u
local notation "F₁" => newFirst x y k v d j u
local notation "M₀" => oldMiddle x y k v b d j u
local notation "M₁" => newMiddle x y k v b d j u

theorem first_cost (hv : Valid v δ) (ha : a^2 = v.g) (hu : u^2 = v.g) :
    (∫ m, ‖F₀ m - F₁ m‖^2 ∂(X).p.dist) ≤
      v.g * (2 * (v.s+v.g+v.t) * (D x y k v d j a + (f).B)) := by
  simp only [oldFirst, newFirst, C, ← smul_sub, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    hu, integral_const_mul, cost, first_power]
  exact mul_le_mul_of_nonneg_left (weighted_power x y k v d j a hv ha) hv.hg.le

theorem middle_cost {κ : ℝ} (hv : Valid v δ) (hu : u^2 = v.g)
    (hκ : 0 ≤ κ) (hc : Capped v.g κ x y) :
    (∫ m, ‖M₀ m - M₁ m‖^2 ∂(X).p.dist) ≤ A ^ 2 * (2 * κ * (f).B) := by
  simp only [oldMiddle, newMiddle, ← smul_sub, norm_smul, mul_pow, Real.norm_eq_abs,
    sq_abs, hu, integral_const_mul, cost_one]
  rw [mul_comm v.g, mul_assoc]
  exact mul_le_mul_of_nonneg_left (second_power x y k v d j hv.hg.le hκ hc) (sq_nonneg _)

/-- Bound used in the comparison of the two observations, before
the subsequent Gaussian replacements. -/
theorem change (hv : Valid v δ) (ha : a^2 = v.g) (hu : u^2 = v.g)
    (hc : Capped v.g 8 x y) (i z : Row) (hD : z.D = D x y k v d j a) (hT : 0 ≤ z.T) :
    (∫ m, ‖F₀ m - F₁ m‖^2 ∂(X).p.dist) + (∫ m, ‖M₀ m - M₁ m‖^2 ∂(X).p.dist) ≤
      64 * weakError v f i z := by
  have he := first_cost x y k v d j a u hv ha hu
  rw [← hD] at he
  have hm := middle_cost x y k v b d j u hv hu (by norm_num : (0:ℝ) ≤ 8) hc
  have hH : 2 * (v.s+v.g+v.t) ≤ 16 := by
    linarith only [hv.near.t_hi, (abs_lt.mp hv.near.s_close).2, exp_one_lt_three, hv.hδ, hv.hg']
  have hf := (f).hB
  have hr : 0 ≤ residual v i z := add_nonneg (add_nonneg i.heB z.heB)
    (mul_nonneg hv.hg.le (add_nonneg i.hDstar z.hDstar))
  have hg := hv.hg.le
  unfold weakError
  linarith only [he,hm,mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hH
    (add_nonneg z.hD hf)) hg, mul_le_mul_of_nonneg_right (dA_bound k v b hv) hf,
    mul_nonneg hg z.hD, mul_nonneg hg hr, z.hG, mul_nonneg (sq_nonneg v.g) hT]

end Six.CrossWeak
