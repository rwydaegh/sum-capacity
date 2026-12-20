import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Ring

/-!
# The posterior comparison in Section 4 of the manuscript

Fix both observations and labels. We work on the two finite supports, so the
posterior is strictly positive on their product. The log-density can include
arbitrary one-word terms. Only the interaction survives comparison with the
product of the posterior's own marginals.
-/

noncomputable section

namespace Letters.Posterior

open Finset

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- First marginal of a joint mass function. -/
def row (p : X → Y → ℝ) (x : X) : ℝ := ∑ y, p x y

/-- Second marginal of a joint mass function. -/
def col (p : X → Y → ℝ) (y : Y) : ℝ := ∑ x, p x y

/-- Independent coupling with the same marginals as a joint probability mass. -/
def independent (p : X → Y → ℝ) (x : X) (y : Y) : ℝ := row p x * col p y

/-- Expectation with respect to a joint mass function. -/
def avg (p c : X → Y → ℝ) : ℝ := ∑ x, ∑ y, p x y * c x y

/-- Relative entropy in nats. The theorems below use positive masses. -/
def kl (p q : X → Y → ℝ) : ℝ := avg p (fun x y => Real.log (p x y / q x y))

variable {p q : X → Y → ℝ}

theorem independent_row (ht : ∑ x, ∑ y, p x y = 1) (x : X) :
    row (independent p) x = row p x := by
  have hc : ∑ y, col p y = 1 := by
    unfold col
    rw [sum_comm, ht]
  change ∑ y, row p x * col p y = row p x
  rw [← mul_sum, hc, mul_one]

theorem independent_col (ht : ∑ x, ∑ y, p x y = 1) (y : Y) :
    col (independent p) y = col p y := by
  have hr : ∑ x, row p x = 1 := ht
  change ∑ x, row p x * col p y = col p y
  rw [← sum_mul, hr, one_mul]

private theorem avg_add (p u v : X → Y → ℝ) :
    avg p (fun x y => u x y + v x y) = avg p u + avg p v := by
  simp only [avg, mul_add, sum_add_distrib]

private theorem avg_sub (p u v : X → Y → ℝ) :
    avg p (fun x y => u x y - v x y) = avg p u - avg p v := by
  simp only [avg, mul_sub, sum_sub_distrib]

private theorem sum_div {I : Type*} [Fintype I] (u : I → ℝ) (s : ℝ) :
    (∑ i, u i) / s = ∑ i, u i / s := by
  simp only [div_eq_mul_inv, sum_mul]

private theorem avg_div (p u : X → Y → ℝ) (s : ℝ) :
    avg p (fun x y => u x y / s) = avg p u / s := by
  simp only [avg, ← mul_div_assoc, sum_div]

private theorem avg_mul_const (p u : X → Y → ℝ) (s : ℝ) :
    avg p (fun x y => u x y * s) = avg p u * s := by
  simp only [avg, ← mul_assoc, sum_mul]

private theorem avg_left (p : X → Y → ℝ) (a : X → ℝ) :
    avg p (fun x _ => a x) = ∑ x, row p x * a x := by
  simp only [avg, row, sum_mul]

private theorem avg_right (p : X → Y → ℝ) (b : Y → ℝ) :
    avg p (fun _ y => b y) = ∑ y, col p y * b y := by
  simp only [avg, col, sum_mul]
  exact sum_comm

private theorem avg_log_form (p c : X → Y → ℝ) (f : X → ℝ) (h : Y → ℝ) (r : ℝ) :
    avg p (fun x y => f x + h y - r * c x y) =
      (∑ x, row p x * f x) + (∑ y, col p y * h y) - r * avg p c := by
  simp only [mul_comm r, avg_sub, avg_add, avg_left, avg_right, avg_mul_const]

private theorem log_term_nonneg {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 ≤ (a - b) * (Real.log a - Real.log b) := by
  rcases le_total a b with hab | hba
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hab)
      (sub_nonpos.mpr (Real.log_le_log ha hab))
  · exact mul_nonneg (sub_nonneg.mpr hba) (sub_nonneg.mpr (Real.log_le_log hb hba))

private theorem log_term_eq_zero {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hz : (a - b) * (Real.log a - Real.log b) = 0) : a = b := by
  rcases mul_eq_zero.mp hz with h | h
  · exact sub_eq_zero.mp h
  · exact Real.strictMonoOn_log.injOn ha hb (sub_eq_zero.mp h)

private theorem symm_kl_sum (hp : ∀ x y, 0 < p x y) (hq : ∀ x y, 0 < q x y) :
    kl p q + kl q p =
      ∑ x, ∑ y, (p x y - q x y) * (Real.log (p x y) - Real.log (q x y)) := by
  simp only [kl, avg]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun y _ => ?_
  rw [Real.log_div (hp x y).ne' (hq x y).ne', Real.log_div (hq x y).ne' (hp x y).ne']
  ring

theorem symm_kl_nonneg (hp : ∀ x y, 0 < p x y) (hq : ∀ x y, 0 < q x y) :
    0 ≤ kl p q + kl q p := by
  rw [symm_kl_sum hp hq]
  exact sum_nonneg fun x _ => sum_nonneg fun y _ => log_term_nonneg (hp x y) (hq x y)

theorem symm_kl_eq_zero_iff (hp : ∀ x y, 0 < p x y) (hq : ∀ x y, 0 < q x y) :
    kl p q + kl q p = 0 ↔ p = q := by
  rw [symm_kl_sum hp hq]
  constructor
  · intro hz
    funext x y
    have nonneg := fun x y => log_term_nonneg (hp x y) (hq x y)
    have hx := (sum_eq_zero_iff_of_nonneg
      (fun x _ => sum_nonneg fun y _ => nonneg x y)).mp hz x (mem_univ x)
    exact log_term_eq_zero (hp x y) (hq x y)
      ((sum_eq_zero_iff_of_nonneg (fun y _ => nonneg x y)).mp hx y (mem_univ y))
  · rintro rfl
    simp

section Rotation

variable {I : Type*} [Fintype I]

/-- Total squared error of the posterior mean at one fixed observation. -/
def mse (p : X → Y → ℝ) (D : X → Y → I → ℝ) : ℝ :=
  ∑ i, avg p (fun x y => (D x y i - avg p (fun u v => D u v i)) ^ 2)

private theorem centered_sq (ht : ∑ x, ∑ y, p x y = 1) (u : X → Y → ℝ) :
    avg p (fun x y => (u x y - avg p u) ^ 2) =
      avg p (fun x y => u x y ^ 2) - (avg p u) ^ 2 := by
  have hc : avg p (fun _ _ => (avg p u) ^ 2) = (avg p u) ^ 2 := by
    rw [avg]
    simp only [← sum_mul, ht, one_mul]
  have he : ∀ a b : ℝ, (a - b) ^ 2 = a ^ 2 - a * (2 * b) + b ^ 2 :=
    fun a b => by ring
  simp only [he, avg_add, avg_sub, avg_mul_const, hc]
  ring

private theorem rotation_sq (a b : ℝ) :
    (((a + b) / Real.sqrt 2) ^ 2 - ((a - b) / Real.sqrt 2) ^ 2) / 2 = a * b := by
  rw [div_pow, div_pow, Real.sq_sqrt (by exact zero_le_two)]
  ring

end Rotation

variable [Nonempty X] [Nonempty Y]

omit [Fintype X] [Nonempty X] in
theorem row_pos (hp : ∀ x y, 0 < p x y) (x : X) : 0 < row p x :=
  sum_pos (fun y _ => hp x y) univ_nonempty

omit [Fintype Y] [Nonempty Y] in
theorem col_pos (hp : ∀ x y, 0 < p x y) (y : Y) : 0 < col p y :=
  sum_pos (fun x _ => hp x y) univ_nonempty

theorem independent_pos (hp : ∀ x y, 0 < p x y) (x : X) (y : Y) :
    0 < independent p x y :=
  mul_pos (row_pos hp x) (col_pos hp y)

variable {c : X → Y → ℝ} {f : X → ℝ} {h : Y → ℝ} {r : ℝ}

/-- The separate log weights and the log marginals cancel exactly. -/
theorem symm_kl_eq_cost (hp : ∀ x y, 0 < p x y) (ht : ∑ x, ∑ y, p x y = 1)
    (hl : ∀ x y, Real.log (p x y) = f x + h y - r * c x y) :
    kl p (independent p) + kl (independent p) p =
      -r * (avg p c - avg (independent p) c) := by
  let F := fun x => f x - Real.log (row p x)
  let H := fun y => h y - Real.log (col p y)
  have he : ∀ x y, Real.log (p x y) - Real.log (independent p x y) =
      F x + H y - r * c x y := by
    intro x y
    unfold independent F H
    rw [hl, Real.log_mul (row_pos hp x).ne' (col_pos hp y).ne']
    ring
  rw [symm_kl_sum hp (independent_pos hp)]
  calc
    _ = avg p (fun x y => F x + H y - r * c x y) -
        avg (independent p) (fun x y => F x + H y - r * c x y) := by
      simp only [he, sub_mul, avg, sum_sub_distrib]
    _ = _ := by
      rw [avg_log_form, avg_log_form]
      simp only [independent_row ht, independent_col ht]
      ring

/-- Includes zero coupling. In that case the symmetrized entropy vanishes,
so the posterior itself equals the independent coupling. -/
theorem avg_le_independent (hp : ∀ x y, 0 < p x y) (ht : ∑ x, ∑ y, p x y = 1)
    (hl : ∀ x y, Real.log (p x y) = f x + h y - r * c x y) (hr : 0 ≤ r) :
    avg p c ≤ avg (independent p) c := by
  have hid := symm_kl_eq_cost hp ht hl
  rcases hr.eq_or_lt with hz | hpos
  · rw [← hz, neg_zero, zero_mul] at hid
    exact le_of_eq (congrArg (fun m => avg m c)
      ((symm_kl_eq_zero_iff hp (independent_pos hp)).mp hid))
  · apply le_of_not_gt
    intro hlt
    have hn := symm_kl_nonneg hp (independent_pos hp)
    rw [hid] at hn
    exact (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hpos) (sub_pos.mpr hlt)).not_ge hn

section Vectors

variable {I : Type*} [Fintype I] {A : X → I → ℝ} {B : Y → I → ℝ}

/-- Cross-covariance in second-moment form, with the marginal means. -/
def crossCov (p : X → Y → ℝ) (A : X → I → ℝ) (B : Y → I → ℝ) : Matrix I I ℝ :=
  Matrix.of fun i j =>
    avg p (fun x y => A x i * B y j) -
    (∑ x, row p x * A x i) * (∑ y, col p y * B y j)

omit [Nonempty X] [Nonempty Y] in
theorem independent_avg_mul (p : X → Y → ℝ) (a : X → ℝ) (b : Y → ℝ) :
    avg (independent p) (fun x y => a x * b y) =
      (∑ x, row p x * a x) * (∑ y, col p y * b y) := by
  unfold avg independent
  rw [sum_mul]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun y _ => ?_
  ring

omit [Nonempty X] [Nonempty Y] in
private theorem avg_dotProduct (p : X → Y → ℝ) (A : X → I → ℝ) (B : Y → I → ℝ) :
    avg p (fun x y => dotProduct (A x) (B y)) =
      ∑ i, avg p (fun x y => A x i * B y i) := by
  simp only [avg, dotProduct, mul_sum]
  rw [sum_comm (s := (univ : Finset I))]
  exact sum_congr rfl fun x _ => sum_comm

omit [Nonempty X] [Nonempty Y] in
theorem trace_crossCov (p : X → Y → ℝ) (A : X → I → ℝ) (B : Y → I → ℝ) :
    (crossCov p A B).trace = avg p (fun x y => dotProduct (A x) (B y)) -
      avg (independent p) (fun x y => dotProduct (A x) (B y)) := by
  simp only [Matrix.trace, Matrix.diag_apply, crossCov, Matrix.of_apply, avg_dotProduct,
    sum_sub_distrib, independent_avg_mul]

omit [Nonempty X] [Nonempty Y] in
/-- The polarizing rotation converts half the difference of the two posterior
mean squared errors into the trace of the posterior cross-covariance. -/
theorem half_mse_diff (ht : ∑ x, ∑ y, p x y = 1) (A : X → I → ℝ) (B : Y → I → ℝ) :
    (mse p (fun x y i => (A x i + B y i) / Real.sqrt 2) -
     mse p (fun x y i => (A x i - B y i) / Real.sqrt 2)) / 2 =
      (crossCov p A B).trace := by
  simp only [mse, Matrix.trace]
  rw [← sum_sub_distrib, sum_div]
  refine sum_congr rfl fun i _ => ?_
  have rearrange (w x y z : ℝ) : (w - x - (y - z)) / 2 = (w - y) / 2 - (x - z) / 2 := by
    ring
  rw [centered_sq ht, centered_sq ht, rearrange, ← avg_sub, ← avg_div]
  simp only [rotation_sq, avg_div, avg_add, avg_sub, avg_left, avg_right,
    Matrix.diag_apply, crossCov, Matrix.of_apply]

/-- The identity in Section 4 for arbitrary finite real vectors. -/
theorem symm_kl_eq_neg_mul_trace (hp : ∀ x y, 0 < p x y) (ht : ∑ x, ∑ y, p x y = 1)
    (hl : ∀ x y, Real.log (p x y) = f x + h y - r * dotProduct (A x) (B y)) :
    kl p (independent p) + kl (independent p) p = -r * (crossCov p A B).trace := by
  rw [trace_crossCov]
  exact symm_kl_eq_cost hp ht hl

theorem trace_crossCov_nonpos (hp : ∀ x y, 0 < p x y) (ht : ∑ x, ∑ y, p x y = 1)
    (hl : ∀ x y, Real.log (p x y) = f x + h y - r * dotProduct (A x) (B y))
    (hr : 0 ≤ r) : (crossCov p A B).trace ≤ 0 := by
  rw [trace_crossCov, sub_nonpos]
  exact avg_le_independent hp ht hl hr

end Vectors

section Gibbs

/-- Positive one-word weights may include likelihood factors and prior masses. -/
def weight (a : X → ℝ) (b : Y → ℝ) (r : ℝ) (c : X → Y → ℝ) (x : X) (y : Y) : ℝ :=
  a x * b y * Real.exp (-r * c x y)

def partition (a : X → ℝ) (b : Y → ℝ) (r : ℝ) (c : X → Y → ℝ) : ℝ :=
  ∑ x, ∑ y, weight a b r c x y

def gibbs (a : X → ℝ) (b : Y → ℝ) (r : ℝ) (c : X → Y → ℝ) (x : X) (y : Y) : ℝ :=
  weight a b r c x y / partition a b r c

variable {a : X → ℝ} {b : Y → ℝ}

omit [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y] in
theorem weight_pos (ha : ∀ x, 0 < a x) (hb : ∀ y, 0 < b y) (x : X) (y : Y) :
    0 < weight a b r c x y :=
  mul_pos (mul_pos (ha x) (hb y)) (Real.exp_pos _)

theorem partition_pos (ha : ∀ x, 0 < a x) (hb : ∀ y, 0 < b y) :
    0 < partition a b r c :=
  sum_pos (fun x _ => sum_pos (fun y _ => weight_pos ha hb x y) univ_nonempty) univ_nonempty

theorem gibbs_pos (ha : ∀ x, 0 < a x) (hb : ∀ y, 0 < b y) (x : X) (y : Y) :
    0 < gibbs a b r c x y :=
  div_pos (weight_pos ha hb x y) (partition_pos ha hb)

theorem gibbs_sum (ha : ∀ x, 0 < a x) (hb : ∀ y, 0 < b y) :
    ∑ x, ∑ y, gibbs a b r c x y = 1 := by
  simp only [gibbs, ← sum_div]
  exact div_self (partition_pos ha hb).ne'

theorem gibbs_log (ha : ∀ x, 0 < a x) (hb : ∀ y, 0 < b y) (x : X) (y : Y) :
    Real.log (gibbs a b r c x y) =
      (Real.log (a x) - Real.log (partition a b r c)) + Real.log (b y) - r * c x y := by
  unfold gibbs
  rw [Real.log_div (weight_pos ha hb x y).ne' (partition_pos ha hb).ne']
  unfold weight
  rw [Real.log_mul (mul_pos (ha x) (hb y)).ne' (Real.exp_pos _).ne',
    Real.log_mul (ha x).ne' (hb y).ne', Real.log_exp]
  ring

/-- Direct application to the normalized product tilt in the manuscript. -/
theorem gibbs_trace_nonpos {I : Type*} [Fintype I] (A : X → I → ℝ) (B : Y → I → ℝ)
    (ha : ∀ x, 0 < a x) (hb : ∀ y, 0 < b y) (hr : 0 ≤ r) :
    (crossCov (gibbs a b r (fun x y => dotProduct (A x) (B y))) A B).trace ≤ 0 :=
  trace_crossCov_nonpos (gibbs_pos ha hb) (gibbs_sum ha hb) (gibbs_log ha hb) hr

end Gibbs

section Likelihood

variable {I : Type*} [Fintype I]

/-- Joint Gaussian log likelihood up to a constant for outputs
`u = A + r B + G` and `v = t B + G'` with independent standard noises.
In the appended channel `t = √(1 - r²)`. The sign argument works for every `t`. -/
def logLike (u v : I → ℝ) (r t : ℝ) (A B : I → ℝ) : ℝ :=
  ∑ i, -((u i - A i - r * B i) ^ 2 + (v i - t * B i) ^ 2) / 2

/-- Only the cross term couples the words. -/
theorem logLike_split (u v : I → ℝ) (r t : ℝ) (A B : I → ℝ) :
    logLike u v r t A B = logLike u v r t A 0 +
      (logLike u v r t 0 B - logLike u v r t 0 0) + -r * dotProduct A B := by
  simp only [logLike, dotProduct, Pi.zero_apply, mul_sum, ← sum_sub_distrib,
    ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  ring

/-- Posterior given the two outputs and the labels absorbed in the prior weights. -/
def channelPosterior (a : X → ℝ) (b : Y → ℝ) (A : X → I → ℝ) (B : Y → I → ℝ)
    (u v : I → ℝ) (r t : ℝ) (x : X) (y : Y) : ℝ :=
  let w := fun i j => a i * b j * Real.exp (logLike u v r t (A i) (B j))
  w x y / ∑ i, ∑ j, w i j

omit [Nonempty X] [Nonempty Y] in
theorem channelPosterior_eq_gibbs (a : X → ℝ) (b : Y → ℝ) (A : X → I → ℝ)
    (B : Y → I → ℝ) (u v : I → ℝ) (r t : ℝ) :
    channelPosterior a b A B u v r t =
      gibbs (fun x => a x * Real.exp (logLike u v r t (A x) 0))
        (fun y => b y * Real.exp (logLike u v r t 0 (B y) - logLike u v r t 0 0))
        r (fun x y => dotProduct (A x) (B y)) := by
  have he (x : X) (y : Y) :
      a x * b y * Real.exp (logLike u v r t (A x) (B y)) =
        (a x * Real.exp (logLike u v r t (A x) 0)) *
        (b y * Real.exp (logLike u v r t 0 (B y) - logLike u v r t 0 0)) *
        Real.exp (-r * dotProduct (A x) (B y)) := by
    rw [logLike_split u v r t (A x) (B y), Real.exp_add, Real.exp_add]
    ring
  funext x y
  simp only [channelPosterior, he, gibbs, partition, weight]

/-- The error difference is nonpositive for each fixed output pair. -/
theorem channel_half_mse_nonpos {a : X → ℝ} {b : Y → ℝ} (ha : ∀ x, 0 < a x)
    (hb : ∀ y, 0 < b y) (A : X → I → ℝ) (B : Y → I → ℝ)
    (u v : I → ℝ) (t : ℝ) (hr : 0 ≤ r) :
    let π := channelPosterior a b A B u v r t
    (mse π (fun x y i => (A x i + B y i) / Real.sqrt 2) -
     mse π (fun x y i => (A x i - B y i) / Real.sqrt 2)) / 2 ≤ 0 := by
  dsimp only
  rw [channelPosterior_eq_gibbs]
  have h₁ := fun x => mul_pos (ha x) (Real.exp_pos (logLike u v r t (A x) 0))
  have h₂ := fun y => mul_pos (hb y)
    (Real.exp_pos (logLike u v r t 0 (B y) - logLike u v r t 0 0))
  rw [half_mse_diff (gibbs_sum h₁ h₂) A B]
  exact gibbs_trace_nonpos A B h₁ h₂ hr

end Likelihood

end Letters.Posterior
