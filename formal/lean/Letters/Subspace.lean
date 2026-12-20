import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Selection of complementary private subspaces in a basis diagonalizing
the first score covariance. On each axis assign the active direction to
the sender with the smaller diagonal entry. This gives R ≤ 2b. -/
noncomputable section

namespace Letters.Subspace
open MeasureTheory Finset Real

variable {ι : Type*} [Fintype ι]

def active (w p r : ι → ℝ) := ∑ i, w i * min (p i) (r i)
def inactive (w p r : ι → ℝ) := ∑ i, w i * (1 - max (p i) (r i))
def share (w p r : ι → ℝ) := ∑ i, w i * (if p i ≤ r i then 1 else 0)
def overlap (w p r : ι → ℝ) := ∑ i, w i * (p i * r i)
def residual (w p : ι → ℝ) := ∑ i, w i * (p i * (1-p i))
def both (w p r : ι → ℝ) := ∑ i, w i * (p i*r i+(1-p i)*(1-r i))
def risk (w p r : ι → ℝ) := active w p r + inactive w p r

variable {w p r : ι → ℝ} {a b d R ρ L : ℝ}

theorem axis {u v : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1) (hv : v ∈ Set.Icc (0:ℝ) 1) :
    min u v + (1-max u v) ≤ 2*(u*v+(1-u)*(1-v)) := by
  have hh : |u-v| ≤ 1 := abs_le.mpr ⟨by linarith [hu.1,hv.2],by linarith [hu.2,hv.1]⟩
  have ht := mul_le_of_le_one_left (abs_nonneg (u-v)) hh
  rw [← sq, sq_abs] at ht
  rcases le_total u v with h|h
  · rw [min_eq_left h,max_eq_right h]
    rw [abs_of_nonpos (sub_nonpos.mpr h)] at ht
    nlinarith [sq_nonneg (u+v-1)]
  · rw [min_eq_right h,max_eq_left h]
    rw [abs_of_nonneg (sub_nonneg.mpr h)] at ht
    nlinarith [sq_nonneg (u+v-1)]

theorem trace_bound (hw : ∀ i, 0 ≤ w i) (hp : ∀ i, p i ∈ Set.Icc (0:ℝ) 1)
    (hr : ∀ i, r i ∈ Set.Icc (0:ℝ) 1) :
    0 ≤ active w p r ∧ 0 ≤ inactive w p r ∧ risk w p r ≤ 2 * both w p r := by
  refine ⟨sum_nonneg fun i _ => mul_nonneg (hw i) (le_min (hp i).1 (hr i).1),
    sum_nonneg fun i _ => mul_nonneg (hw i) (sub_nonneg.mpr (max_le (hp i).2 (hr i).2)),?_⟩
  rw [risk,active,inactive,both,← sum_add_distrib,mul_sum]
  apply sum_le_sum
  intro i _
  rw [← mul_add, mul_left_comm (2:ℝ)]
  exact mul_le_mul_of_nonneg_left (axis (hp i) (hr i)) (hw i)

theorem residual_bound (hw : ∀ i, 0 ≤ w i) (p r : ι → ℝ) :
    residual w p + residual w r ≤ both w p r := by
  rw [residual,residual,both,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (p i+r i-1)]) (hw i)

theorem trace_eq (w p r : ι → ℝ) :
    2 * overlap w p r = both w p r + (active w p r - inactive w p r) := by
  rw [overlap,both,active,inactive,mul_sum,← sum_sub_distrib,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rcases le_total (p i) (r i) with h|h
  · rw [min_eq_left h,max_eq_right h]; ring
  · rw [min_eq_right h,max_eq_left h]; ring

theorem score_bound (hw : ∀ i, 0 ≤ w i) (hp : ∀ i, p i ∈ Set.Icc (0:ℝ) 1)
    (hr : ∀ i, r i ∈ Set.Icc (0:ℝ) 1) (hρ : 0 < ρ) (hρ' : ρ < 1)
    (hs : ρ*overlap w p r - ρ^2 * √(residual w p * residual w r) ≤ √(2*d*risk w p r)) :
    ρ/2 * ((1-ρ)*risk w p r/2 + (active w p r - inactive w p r)) ≤ √(2*d*risk w p r) := by
  have h (u : ι → ℝ) (hu : ∀ i, u i ∈ Set.Icc (0:ℝ) 1) : 0 ≤ residual w u :=
    sum_nonneg fun i _ => mul_nonneg (hw i)
      (mul_nonneg (hu i).1 (sub_nonneg.mpr (hu i).2))
  have hsqrt : 2*√(residual w p * residual w r) ≤ both w p r := by
    rw [sqrt_mul (h p hp)]
    refine le_trans ?_ (residual_bound hw p r)
    nlinarith [sq_nonneg (√(residual w p)-√(residual w r)),
      sq_sqrt (h p hp),sq_sqrt (h r hr)]
  have ht := (trace_bound hw hp hr).2.2
  have ha := mul_le_mul_of_nonneg_left ht (mul_nonneg hρ.le (sub_nonneg.mpr hρ'.le))
  have hb := mul_le_mul_of_nonneg_left hsqrt (sq_nonneg ρ)
  have hc := congrArg (ρ * ·) (trace_eq w p r)
  linarith only [ha,hb,hc,hs]

def step (ρ L : ℝ) := min L (log (1+(1-ρ)/4))
def coeff (ρ : ℝ) := ρ*(1-ρ)/8
def factor (ρ L : ℝ) := (2 / coeff ρ) * (1 / coeff ρ + ρ / (2 * step ρ L))

theorem step_pos (hρ : ρ < 1) (hL : 0 < L) : 0 < step ρ L :=
  lt_min hL (log_pos (by linarith))

theorem coeff_pos (hρ : 0 < ρ) (hρ' : ρ < 1) : 0 < coeff ρ :=
  div_pos (mul_pos hρ (by linarith)) (by norm_num)

/-- A single short interval in the two-observation comparison suffices. -/
theorem intercept (ha : 0 ≤ a) (hb : 0 ≤ b) (hρ : ρ < 1) (hL : 0 < L)
    {q : ℝ → ℝ} (hi : IntervalIntegrable q volume 0 (step ρ L))
    (hm : ∀ s ∈ Set.Icc (0:ℝ) L, q s ≤ exp s * a - exp (-s) * b)
    (h : 0 ≤ d + ∫ s in (0:ℝ)..step ρ L, q s) :
    -(d / step ρ L) - (1-ρ)*(a+b)/4 ≤ a-b := by
  have ht := step_pos hρ hL
  have hu : ∀ s ∈ Set.Icc (0:ℝ) (step ρ L), q s ≤ (a-b) + (1-ρ)*(a+b)/4 := by
    intro s hs
    have hu := hm s ⟨hs.1, hs.2.trans (min_le_left _ _)⟩
    have he : exp s ≤ 1 + (1-ρ)/4 := by
      exact (exp_le_exp.mpr (hs.2.trans (min_le_right _ _))).trans_eq
        (exp_log (by linarith : 0 < 1+(1-ρ)/4))
    have hl : 1 - (1-ρ)/4 ≤ exp (-s) := by
      linarith [add_one_le_exp s,add_one_le_exp (-s)]
    linarith only [hu,mul_le_mul_of_nonneg_right he ha,mul_le_mul_of_nonneg_right hl hb]
  have hv := intervalIntegral.integral_mono_on ht.le hi intervalIntegrable_const hu
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hv
  rw [sub_le_iff_le_add, ← neg_div, div_le_iff₀ ht]
  linarith only [hv,h]

theorem absorb {h D : ℝ} (hh : 0 < h) (hd : 0 ≤ d) (hr : 0 ≤ R)
    (hu : h*R ≤ √(2*d*R) + D*d) : R ≤ (2/h)*(1/h+D)*d := by
  have hs : √(2*d*R) ≤ h*R/2+d/h := by
    apply (sqrt_le_iff).mpr
    refine ⟨by positivity,?_⟩
    nlinarith [sq_nonneg (h*R/2-d/h), show h*R*(d/h) = d*R by field_simp]
  have hl : h*R ≤ 2*(d/h+D*d) := by linarith
  rw [← mul_le_mul_iff_right₀ hh]
  exact hl.trans_eq (by field_simp)

theorem risk_bound (hw : ∀ i, 0 ≤ w i) (hp : ∀ i, p i ∈ Set.Icc (0:ℝ) 1)
    (hr : ∀ i, r i ∈ Set.Icc (0:ℝ) 1) (hρ : 0 < ρ) (hρ' : ρ < 1) (hL : 0 < L)
    (hd : 0 ≤ d)
    (hs : ρ*overlap w p r - ρ^2 * √(residual w p * residual w r) ≤ √(2*d*risk w p r))
    {q : ℝ → ℝ} (hi : IntervalIntegrable q volume 0 (step ρ L))
    (hm : ∀ s ∈ Set.Icc (0:ℝ) L, q s ≤ exp s * active w p r - exp (-s) * inactive w p r)
    (h : 0 ≤ d + ∫ s in (0:ℝ)..step ρ L, q s) :
    risk w p r ≤ factor ρ L * d := by
  obtain ⟨ha,hb,_⟩ := trace_bound hw hp hr
  have h₁ := score_bound hw hp hr hρ hρ' hs
  have h₂ := mul_le_mul_of_nonneg_left (intercept ha hb hρ' hL hi hm h) hρ.le
  apply absorb (coeff_pos hρ hρ') hd (show 0 ≤ risk w p r from add_nonneg ha hb)
  rw [show ρ / (2 * step ρ L)*d = ρ * (d / step ρ L)/2 by ring]
  unfold coeff risk at *
  linarith only [h₁,h₂]

/-- For nonnegative s, the two inequalities state that Fisher information
decreases and that the mean square estimation error increases with noise. -/
def MonotoneAt (s : ℝ) (u v : ι → ℝ) :=
  ∀ i, v i ≤ u i ∧ 1-u i ≤ exp s * (1-exp s*v i)

def trace (w : ι → ℝ) (K J : ℝ → ι → ℝ) (s : ℝ) :=
  ∑ i, w i * (exp s * (K s i + J s i) - 1)

theorem trace_le (hw : ∀ i, 0 ≤ w i) {K J : ℝ → ι → ℝ} {s : ℝ}
    (hk : MonotoneAt s p (K s)) (hj : MonotoneAt s r (J s)) :
    trace w K J s ≤ exp s * active w p r - exp (-s) * inactive w p r := by
  rw [trace,active,inactive,mul_sum,mul_sum,← sum_sub_distrib]
  refine sum_le_sum fun i _ => ?_
  have h (u v : ι → ℝ) (hu : MonotoneAt s u v) :
      exp s * v i - 1 ≤ -(exp (-s)*(1-u i)) := by
    have hh := mul_le_mul_of_nonneg_left (hu i).2 (exp_pos (-s)).le
    rw [← mul_assoc,← exp_add,neg_add_cancel,exp_zero,one_mul] at hh
    linarith
  rw [mul_left_comm (exp s),mul_left_comm (exp (-s)),← mul_sub]
  apply mul_le_mul_of_nonneg_left _ (hw i)
  rcases le_total (p i) (r i) with hpr|hpr
  · rw [min_eq_left hpr,max_eq_right hpr]
    linarith only [h _ _ hj,mul_le_mul_of_nonneg_left (hk i).1 (exp_pos s).le]
  · rw [min_eq_right hpr,max_eq_left hpr]
    linarith only [h _ _ hk,mul_le_mul_of_nonneg_left (hj i).1 (exp_pos s).le]

/-- The rate can only increase if the interference is revealed. Here
u is the resulting upper estimate before averaging over the interval. -/
theorem individual {u β : ℝ} {F : ℝ → ℝ}
    (hL : 0 < L) (hr : 0 ≤ R) (hf : IntervalIntegrable F volume 0 L)
    (hu : u ≤ ∫ t in (0:ℝ)..L, F t)
    (h : ∀ t ∈ Set.Icc (0:ℝ) L, F t ≤ β + exp t * R) :
    u ≤ β * L + L * exp L * R := by
  have hh : ∀ t ∈ Set.Icc (0:ℝ) L, F t ≤ β + exp L*R :=
    fun t ht => (h t ht).trans (add_le_add_right
      (mul_le_mul_of_nonneg_right (exp_le_exp.mpr ht.2) hr) β)
  have he := hu.trans (intervalIntegral.integral_mono_on hL.le hf intervalIntegrable_const hh)
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at he
  linarith

theorem allocation {u v β : ℝ}
    (hd : 0 ≤ d) (hL : 0 < L) (hR : R ≤ factor ρ L * d)
    (hu : u ≤ β*L + L*exp L * R) (hv : v ≤ (1-β)*L + L*exp L * R)
    (hs : u + v = L - d) :
    |u-β*L| ≤ (1+L*exp L*factor ρ L)*d ∧
    |v-(1-β)*L| ≤ (1+L*exp L*factor ρ L)*d := by
  have he := mul_le_mul_of_nonneg_left hR (show 0 ≤ L * exp L by positivity)
  rw [abs_le,abs_le]
  constructor <;> constructor <;> linarith

def derivative (w : ι → ℝ) (K : ℝ → ι → ℝ) (t : ℝ) :=
  ∑ i, w i * (1-exp (-t)*K (-t) i)

/-- The scaled noise-estimation error does not increase when
the noise variance decreases from 1 to exp (-t). -/
def Below (t : ℝ) (p : ι → ℝ) (K : ℝ → ι → ℝ) :=
  ∀ i, 0 ≤ K (-t) i ∧ exp (-t) * (1-exp (-t)*K (-t) i) ≤ 1 - p i

theorem derivative_le (hw : ∀ i, 0 ≤ w i) (hw₁ : ∑ i, w i = 1)
    (hp : ∀ i, p i ∈ Set.Icc (0:ℝ) 1) (hr : ∀ i, r i ∈ Set.Icc (0:ℝ) 1)
    {K J : ℝ → ι → ℝ} {t : ℝ} (hk : Below t p K) (hj : Below t r J) :
    derivative w K t ≤ share w p r + exp t * risk w p r ∧
    derivative w J t ≤ 1 - share w p r + exp t * risk w p r := by
  have bound (u : ι → ℝ) (V : ℝ → ι → ℝ) (hv : Below t u V) (i : ι) :
      1-exp (-t)*V (-t) i ≤ 1 ∧ 1-exp (-t)*V (-t) i ≤ exp t*(1-u i) := by
    refine ⟨sub_le_self _ (mul_nonneg (exp_pos _).le (hv i).1),?_⟩
    have hh := mul_le_mul_of_nonneg_left (hv i).2 (exp_pos t).le
    rw [← mul_assoc,← exp_add,add_neg_cancel,exp_zero,one_mul] at hh
    exact hh
  have hin : inactive w p r ≤ risk w p r :=
    le_add_of_nonneg_left (trace_bound hw hp hr).1
  have hu := mul_le_mul_of_nonneg_left hin (exp_pos t).le
  constructor
  · refine le_trans ?_ (add_le_add_right hu (share w p r))
    rw [derivative,share,inactive,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    rw [mul_left_comm (exp t),← mul_add]
    apply mul_le_mul_of_nonneg_left _ (hw i)
    by_cases h : p i ≤ r i
    · rw [ite_eq_left h,max_eq_right h]
      exact (bound _ _ hk i).1.trans (le_add_of_nonneg_right
        (mul_nonneg (exp_pos t).le (sub_nonneg.mpr (hr i).2)))
    · rw [ite_eq_right h,max_eq_left (le_of_not_ge h),zero_add]
      exact (bound _ _ hk i).2
  · refine le_trans ?_ (add_le_add_right hu (1-share w p r))
    rw [← hw₁,derivative,share,inactive,mul_sum,← sum_sub_distrib,← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    rw [mul_left_comm (exp t)]
    by_cases h : p i ≤ r i
    · rw [ite_eq_left h,max_eq_right h,mul_one,sub_self,zero_add]
      exact mul_le_mul_of_nonneg_left (bound _ _ hj i).2 (hw i)
    · rw [ite_eq_right h,max_eq_left (le_of_not_ge h),mul_zero,sub_zero]
      have h₀ := mul_nonneg (exp_pos t).le (sub_nonneg.mpr (hp i).2)
      exact (mul_le_of_le_one_right (hw i) (bound _ _ hj i).1).trans
        (le_add_of_nonneg_right (mul_nonneg (hw i) h₀))

theorem rank_control (hw : ∀ i, 0 ≤ w i) (hw₁ : ∑ i, w i = 1)
    (hp : ∀ i, p i ∈ Set.Icc (0:ℝ) 1)
    (hr : ∀ i, r i ∈ Set.Icc (0:ℝ) 1) (hρ : 0 < ρ) (hρ' : ρ < 1) (hL : 0 < L)
    (hd : 0 ≤ d)
    (hs : ρ*overlap w p r - ρ^2 * √(residual w p * residual w r) ≤ √(2*d*risk w p r))
    {K J : ℝ → ι → ℝ}
    (hk : ∀ s ∈ Set.Icc (0:ℝ) L, MonotoneAt s p (K s))
    (hj : ∀ s ∈ Set.Icc (0:ℝ) L, MonotoneAt s r (J s))
    (hi : IntervalIntegrable (trace w K J) volume 0 (step ρ L))
    (h : 0 ≤ d + ∫ s in (0:ℝ)..step ρ L, trace w K J s)
    {u v : ℝ}
    (hf : IntervalIntegrable (derivative w K) volume 0 L)
    (hg : IntervalIntegrable (derivative w J) volume 0 L)
    (hu : u ≤ ∫ t in (0:ℝ)..L, derivative w K t)
    (hv : v ≤ ∫ t in (0:ℝ)..L, derivative w J t)
    (hu' : ∀ t ∈ Set.Icc (0:ℝ) L, Below t p K)
    (hv' : ∀ t ∈ Set.Icc (0:ℝ) L, Below t r J)
    (hsum : u+v = L-d) :
    risk w p r ≤ factor ρ L * d ∧
    |u-share w p r*L| ≤ (1+L*exp L*factor ρ L)*d ∧
    |v-(1-share w p r)*L| ≤ (1+L*exp L*factor ρ L)*d := by
  have ha := risk_bound hw hp hr hρ hρ' hL hd hs hi
    (fun s hst => trace_le hw (hk s hst) (hj s hst)) h
  have hb := trace_bound hw hp hr
  have hc : 0 ≤ risk w p r := add_nonneg hb.1 hb.2.1
  have hder := fun t ht => derivative_le hw hw₁ hp hr (hu' t ht) (hv' t ht)
  exact ⟨ha,allocation hd hL ha (individual hL hc hf hu (fun t ht => (hder t ht).1))
    (individual hL hc hg hv (fun t ht => (hder t ht).2)) hsum⟩

end Letters.Subspace
