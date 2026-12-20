import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Exponential moments after truncation

For a fixed direction, x is the projection before truncation and u is its
value after truncation. The decision to replace x by zero can depend on the
entire vector. We use even degree k = 2m + 2. A comparison with the series
for exp (2z) gives a geometric remainder without Stirling's formula.
-/

namespace Letters.Truncation

open Finset Real Filter Topology

/-- Terms of degree less than n. -/
noncomputable def poly (n : ℕ) (z : ℝ) : ℝ := ∑ i ∈ range n, z ^ i / (i.factorial : ℝ)

/-- The n terms starting at degree two. -/
noncomputable def higher (n : ℕ) (z : ℝ) : ℝ :=
  ∑ j ∈ range n, z ^ (j + 2) / ((j + 2).factorial : ℝ)

lemma split_poly (n : ℕ) (z : ℝ) : poly (n + 2) z = 1 + z + higher n z := by
  unfold poly higher
  rw [Nat.add_comm n, sum_range_add]
  simp [sum_range_succ, Nat.add_comm 2]

lemma poly_succ (n : ℕ) (z : ℝ) :
    poly (n + 1) z = poly n z + z ^ n / (n.factorial : ℝ) :=
  sum_range_succ _ _

lemma poly_deriv (n : ℕ) (z : ℝ) : HasDerivAt (poly (n + 1)) (poly n z) z := by
  induction n with
  | zero =>
    rw [show poly (0+1) = fun _ => 1 by ext; simp [poly]]
    simpa [poly] using (hasDerivAt_const z (1 : ℝ))
  | succ n ih =>
    have h := ih.add ((hasDerivAt_pow (n+1) z).div_const ((n+1).factorial : ℝ))
    rw [show poly (n + 1 + 1) = poly (n + 1) +
        (fun x : ℝ => x ^ (n + 1) / ((n+1).factorial : ℝ)) from funext (poly_succ (n+1))]
    rw [poly_succ n z]
    convert h using 1
    simp [Nat.factorial_succ]
    field_simp

/-- On the negative half-line, the even Taylor section lies above exp.
Differentiate the product with the integrating factor exp (-z). -/
lemma negative_section (m : ℕ) {z : ℝ} (hz : z ≤ 0) :
    exp z ≤ poly (2 * m + 1) z := by
  let f := fun t => exp (-t) * poly (2 * m + 1) t
  have df (t : ℝ) : HasDerivAt f
      (exp (-t) * -1 * poly (2 * m + 1) t + exp (-t) * poly (2 * m) t) t :=
    (hasDerivAt_neg' t).exp.mul (poly_deriv (2 * m) t)
  have anti : Antitone f := by
    apply antitone_of_deriv_nonpos (fun t => (df t).differentiableAt)
    intro t
    rw [(df t).deriv, poly_succ, pow_mul]
    linarith only [show 0 ≤ exp (-t) * ((t ^ 2) ^ m / ((2*m).factorial : ℝ)) by positivity]
  have h := anti hz
  have h0 : f 0 = 1 := by simp [f, poly, sum_range_succ']
  rw [h0] at h
  change 1 ≤ exp (-z) * _ at h
  rw [exp_neg, inv_mul_eq_div, le_div_iff₀ (exp_pos z), one_mul] at h
  exact h

lemma higher_nonneg (m : ℕ) (z : ℝ) : 0 ≤ higher (2*m+1) z := by
  rcases le_total 0 z with h|h
  · exact sum_nonneg fun j _ => by positivity
  have hp := negative_section (m+1) h
  rw [show 2*(m+1)+1 = 2*m+1+2 by omega, split_poly] at hp
  linarith [Real.add_one_le_exp z]

lemma poly_tendsto (z : ℝ) : Tendsto (fun n => poly n z) atTop (𝓝 (exp z)) := by
  rw [Real.exp_eq_exp_ℝ]
  exact (NormedSpace.expSeries_div_hasSum_exp z).tendsto_sum_nat

lemma higher_tendsto (z : ℝ) :
    Tendsto (fun n => higher n z) atTop (𝓝 (exp z - (1 + z))) := by
  have h := ((poly_tendsto z).comp (tendsto_add_atTop_nat 2)).sub_const (1 + z)
  simpa [Function.comp_def, split_poly] using h

/-- The factor 2⁻ⁿ comes from the terms of degree at least n in exp (2z). -/
lemma positive_section (n : ℕ) {z : ℝ} (hz : 0 ≤ z) :
    exp z - (1 + z) ≤ higher n z + z ^ 2 / 2 ^ n * exp (2*z) := by
  apply le_of_tendsto (higher_tendsto z)
  filter_upwards [eventually_ge_atTop n] with N hN
  unfold higher
  rw [← sub_le_iff_le_add', ← sum_Ico_eq_sub _ hN]
  calc
    _ ≤ ∑ j ∈ Ico n N, (z ^ 2 / 2 ^ n) * ((2*z) ^ j / (j.factorial : ℝ)) := by
      apply sum_le_sum
      intro j hj
      have h := (mem_Ico.mp hj).1
      rw [mul_pow, pow_add]
      have hfac : (j.factorial : ℝ) ≤ ((j+2).factorial : ℝ) := by
        exact_mod_cast Nat.factorial_le (by omega : j ≤ j+2)
      have hp : (2 : ℝ)^n ≤ 2^j := pow_le_pow_right₀ (by norm_num) h
      field_simp
      nlinarith only [mul_le_mul_of_nonneg_left
        (mul_le_mul hp hfac (by positivity) (by positivity)) (show 0 ≤ z ^ j * z ^ 2 by positivity)]
    _ ≤ ∑ j ∈ range N, (z ^ 2 / 2 ^ n) * ((2*z) ^ j / (j.factorial : ℝ)) :=
      sum_le_sum_of_subset_of_nonneg
        (fun j hj => mem_range.mpr (mem_Ico.mp hj).2) (fun j _ _ => by positivity)
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg (by positivity) _) (by positivity)


/-- The classical standard Gaussian moment formula. -/
noncomputable def gaussian (j : ℕ) : ℝ :=
  if j % 2 = 0 then (j.factorial : ℝ) / (2 ^ (j/2) * ((j/2).factorial : ℝ)) else 0

lemma even_term (a : ℕ) (s : ℝ) :
    s ^ (2*a) / ((2*a).factorial : ℝ) * gaussian (2*a) =
      (s^2/2)^a / (a.factorial : ℝ) := by
  unfold gaussian
  rw [ite_eq_left (by omega), show 2*a/2 = a by omega, pow_mul, div_pow]
  field_simp

lemma gaussian_sum (m : ℕ) (s : ℝ) :
    (∑ j ∈ range (2*m+1), s ^ (j+2) / ((j+2).factorial : ℝ) * gaussian (j+2)) =
      poly (m+2) (s^2/2) - 1 := by
  induction m with
  | zero =>
    rw [Nat.mul_zero, zero_add, sum_range_one, zero_add, even_term 1]
    norm_num [poly, sum_range_succ]
  | succ m ih =>
    rw [show 2*(m+1)+1 = 2*m+1+1+1 by omega, sum_range_succ, sum_range_succ, ih]
    rw [show 2*m+1+1+2 = 2*(m+2) by omega, even_term]
    have h : gaussian (2*m+1+2) = 0 := ite_eq_right (by omega)
    rw [h, show m+1+2 = m+2+1 by omega, poly_succ (m+2)]
    ring

variable {ι : Type*} [Fintype ι]

/-- Summing the directional moment bounds with nonnegative coefficients. -/
theorem moment_comparison {w x : ι → ℝ} {m : ℕ} {s ε : ℝ} (hs : 0 ≤ s) (hε : 0 ≤ ε)
    (mom : ∀ j : ℕ, 2 ≤ j → j ≤ 2*m+2 →
      ∑ i, w i * x i ^ j ≤ gaussian j + ε) :
    ∑ i, w i * higher (2*m+1) (s*x i) ≤ exp (s^2/2) - 1 + ε * s^2 * exp s := by
  unfold higher
  simp_rw [mul_sum]
  rw [sum_comm]
  calc
    _ ≤ ∑ j ∈ range (2*m+1),
        (s ^ (j+2) / ((j+2).factorial : ℝ) * gaussian (j+2) +
         ε * s^2 * (s^j / (j.factorial : ℝ))) := by
      apply sum_le_sum
      intro j hj
      have hj' := mem_range.mp hj
      have h := mom (j+2) (by omega) (by omega)
      calc
        _ = s ^ (j+2) / ((j+2).factorial : ℝ) * (∑ i, w i * x i ^ (j+2)) := by
          rw [mul_sum]
          apply sum_congr rfl
          intro i _
          rw [mul_pow]
          ring
        _ ≤ s ^ (j+2) / ((j+2).factorial : ℝ) * (gaussian (j+2) + ε) :=
          mul_le_mul_of_nonneg_left h (by positivity)
        _ ≤ _ := by
          rw [mul_add]
          refine add_le_add le_rfl ?_
          rw [pow_add]
          have hf : (j.factorial : ℝ) ≤ ((j+2).factorial : ℝ) := by
            exact_mod_cast Nat.factorial_le (by omega : j ≤ j+2)
          calc
            _ = ε * s^2 * (s^j / ((j+2).factorial : ℝ)) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_left (by positivity) (by positivity) hf) (by positivity)
    _ ≤ _ := by
      rw [sum_add_distrib, gaussian_sum, ← mul_sum]
      exact add_le_add (sub_le_sub (Real.sum_le_exp_of_nonneg (by positivity) _) le_rfl)
        (mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg hs _) (by positivity))


/-- The error coefficient for shifts of length at most 3R. -/
noncomputable def remainder (m : ℕ) (R : ℝ) : ℝ :=
  R^2 / 2^(2*m+1) * exp (6*R^2)

lemma pointwise {x u R s : ℝ} (m : ℕ) (hs : 0 ≤ s) (hR : 0 ≤ R)
    (small : s ≤ 3*R) (hu : |u| ≤ R) (clip : u = x ∨ u = 0) :
    exp (s*u) ≤ 1 + s*u + higher (2*m+1) (s*x) + remainder m R * s^2 := by
  have hc : higher (2*m+1) (s*u) ≤ higher (2*m+1) (s*x) := by
    rcases clip with rfl|rfl
    · exact le_rfl
    · simpa [higher] using higher_nonneg m (s*x)
  have he : 0 ≤ remainder m R * s^2 := by unfold remainder; positivity
  rcases le_total (s*u) 0 with hz|hz
  · have h := negative_section (m+1) hz
    rw [show 2*(m+1)+1 = 2*m+1+2 by omega, split_poly] at h
    linarith
  have h := positive_section (2*m+1) hz
  have hu' := le_trans (le_abs_self u) hu
  have hsu : s*u ≤ s*R := mul_le_mul_of_nonneg_left hu' hs
  have hsr : 2*(s*u) ≤ 6*R^2 := by nlinarith
  have err : (s*u)^2 / 2^(2*m+1) * exp (2*(s*u)) ≤ remainder m R * s^2 := by
    calc
      _ ≤ (s*R)^2 / 2^(2*m+1) * exp (6*R^2) := by
        exact mul_le_mul (div_le_div_of_nonneg_right (pow_le_pow_left₀ hz hsu 2) (by positivity))
          (exp_le_exp.mpr hsr) (by positivity) (by positivity)
      _ = _ := by unfold remainder; ring
  linarith

theorem uncentered {w x u : ι → ℝ} {m : ℕ} {R s ε : ℝ}
    (hw : ∀ i, 0 ≤ w i) (mass : ∑ i, w i = 1)
    (hs : 0 ≤ s) (hR : 0 ≤ R) (small : s ≤ 3*R) (hε : 0 ≤ ε)
    (hu : ∀ i, |u i| ≤ R) (clip : ∀ i, u i = x i ∨ u i = 0)
    (mom : ∀ j : ℕ, 2 ≤ j → j ≤ 2*m+2 →
      ∑ i, w i * x i ^ j ≤ gaussian j + ε) :
    ∑ i, w i * exp (s * u i) ≤ exp (s^2/2) + s * (∑ i, w i * u i) +
      (ε * exp (3*R) + remainder m R) * s^2 := by
  have h := sum_le_sum (s := univ) (fun i _ =>
    mul_le_mul_of_nonneg_left (pointwise m hs hR small (hu i) (clip i)) (hw i))
  simp only [mul_add, mul_one, sum_add_distrib, ← sum_mul, mass, one_mul] at h
  have hm : ∑ i, w i * (s * u i) = s * (∑ i, w i * u i) := by
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by ring
  rw [hm] at h
  linarith only [h, moment_comparison hs hε mom,
    mul_le_mul_of_nonneg_left (exp_le_exp.mpr small) (show 0 ≤ ε * s^2 by positivity)]


lemma center {A μ η s d : ℝ} (hs : 0 ≤ s) (hη : 0 ≤ η) (hd : 0 ≤ d)
    (mean : -η ≤ μ) (ha : A ≤ exp (s^2/2) + s*μ + d*s^2) :
    A * exp (-(s*μ)) ≤ exp ((1 + 2*(d+η))*s^2/2) := by
  let t := s^2/2
  have ht : 0 ≤ t := by unfold t; positivity
  have hn : exp (-t) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  have hc : 1 - exp (-t) ≤ s := by
    rcases le_total s 1 with h|h
    · have h' := Real.one_sub_le_exp_neg t
      unfold t at *
      nlinarith
    · linarith [exp_pos (-t)]
  have he : exp t * exp (-t) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
  have h : A * exp (-t) ≤ exp (s*μ + (d+η)*s^2) := by
    apply le_trans _ (Real.add_one_le_exp _)
    change A ≤ exp t + _ + _ at ha
    linarith only [mul_le_mul_of_nonneg_right ha (exp_pos (-t)).le, he,
      mul_le_mul_of_nonneg_left mean (mul_nonneg hs (sub_nonneg.mpr hn)),
      mul_le_mul_of_nonneg_left hc (mul_nonneg hη hs),
      mul_le_mul_of_nonneg_left hn (show 0 ≤ d*s^2 by positivity)]
  have hh := mul_le_mul_of_nonneg_right h (exp_pos (t - s*μ)).le
  rw [mul_assoc, ← exp_add, ← exp_add, show -t + (t - s*μ) = -(s*μ) by ring] at hh
  rw [show (1 + 2*(d+η))*s^2/2 = s*μ + (d+η)*s^2 + (t - s*μ) by unfold t; ring]
  exact hh

/-- Finite-law, one-direction version of the centered log-MGF estimate.
Only a lower bound on the mean is needed in this direction. -/
theorem log_mgf {w x u : ι → ℝ} {m : ℕ} {R s ε η : ℝ}
    (hw : ∀ i, 0 ≤ w i) (mass : ∑ i, w i = 1)
    (hs : 0 ≤ s) (hR : 0 ≤ R) (hε : 0 ≤ ε) (hη : 0 ≤ η) (smallMean : η ≤ R/2)
    (hu : ∀ i, |u i| ≤ R) (clip : ∀ i, u i = x i ∨ u i = 0)
    (mean : -η ≤ ∑ i, w i * u i)
    (mom : ∀ j : ℕ, 2 ≤ j → j ≤ 2*m+2 →
      ∑ i, w i * x i ^ j ≤ gaussian j + ε) :
    log (∑ i, w i * exp (s * (u i - ∑ j, w j * u j))) ≤
      (1 + 2*(ε * exp (3*R) + remainder m R + η))*s^2/2 := by
  let μ := ∑ i, w i * u i
  have pos : 0 < ∑ i, w i * exp (s * (u i - μ)) := by
    have hex : ∃ i, 0 < w i := by
      by_contra! h
      have hh := sum_nonpos (s := univ) (fun i _ => h i)
      linarith
    obtain ⟨i, hi⟩ := hex
    exact sum_pos' (fun j _ => mul_nonneg (hw j) (exp_pos _).le)
      ⟨i, mem_univ i, mul_pos hi (exp_pos _)⟩
  apply (Real.log_le_iff_le_exp pos).mpr
  have hd : 0 ≤ ε * exp (3*R) + remainder m R := by unfold remainder; positivity
  rcases le_total s (3*R) with small|large
  · have h := center hs hη hd mean (uncentered hw mass hs hR small hε hu clip mom)
    rw [sum_mul] at h
    simpa only [μ, mul_sub, exp_sub, exp_neg, div_eq_mul_inv, mul_assoc] using h
  have b : ∀ i, s * (u i - μ) ≤ s^2/2 := by
    intro i
    have h := (le_abs_self (u i)).trans (hu i)
    change -η ≤ μ at mean
    nlinarith [mul_le_mul_of_nonneg_left (show 2*(u i - μ) ≤ s by linarith) hs]
  apply le_trans (sum_le_sum (s := univ) fun i _ =>
    mul_le_mul_of_nonneg_left (exp_le_exp.mpr (b i)) (hw i))
  rw [← sum_mul, mass, one_mul]
  apply exp_le_exp.mpr
  linarith only [mul_nonneg (add_nonneg hd hη) (sq_nonneg s)]


/-- Radial Markov estimate, valid for any exponent l ≥ 4. -/
theorem fourth_tail {w a : ι → ℝ} {l : ℕ} {R M : ℝ} (hw : ∀ i, 0 ≤ w i)
    (ha : ∀ i, 0 ≤ a i) (hR : 0 < R) (hl : 4 ≤ l)
    (moment : ∑ i, w i * a i ^ l ≤ M) :
    (∑ i, w i * (if R < a i then 1 + a i ^ 4 else 0)) ≤ (1 + R^4) * M / R^l := by
  apply (le_div_iff₀ (pow_pos hR l)).mpr
  apply le_trans _ (mul_le_mul_of_nonneg_left moment (show 0 ≤ 1 + R^4 by positivity))
  rw [sum_mul, mul_sum]
  apply sum_le_sum
  intro i _
  have hn := ha i
  have hp := hw i
  split_ifs with h
  · have h1 := pow_le_pow_left₀ hR.le h.le l
    have h2 : a i ^ 4 * R ^ l ≤ R ^ 4 * a i ^ l := by
      conv_lhs => rhs; rw [show l = 4 + (l-4) by omega, pow_add]
      conv_rhs => rhs; rw [show l = 4 + (l-4) by omega, pow_add]
      rw [← mul_assoc, mul_comm (a i ^ 4), mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR.le h.le (l-4)) (by positivity))
        (by positivity)
    linarith only [mul_le_mul_of_nonneg_left h1 hp, mul_le_mul_of_nonneg_left h2 hp]
  · simp only [mul_zero, zero_mul]
    positivity

/-- A lower bound on the clipped mean from the first moment and the radial
tail. The inequality is one-sided because s is a nonnegative test length. -/
theorem clipped_mean {w x a : ι → ℝ} {R ε τ : ℝ} (hw : ∀ i, 0 ≤ w i)
    (hx : ∀ i, |x i| ≤ a i)
    (first : -ε ≤ ∑ i, w i * x i)
    (tail : (∑ i, w i * (if R < a i then 1 + a i ^ 4 else 0)) ≤ τ) :
    -(ε + τ) ≤ ∑ i, w i * (if R < a i then 0 else x i) := by
  have h : ∑ i, w i * x i ≤
      (∑ i, w i * (if R < a i then 0 else x i)) +
      (∑ i, w i * (if R < a i then 1 + a i ^ 4 else 0)) := by
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro i _
    rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ (hw i)
    split_ifs with h
    · have h' := (le_abs_self (x i)).trans (hx i)
      rcases le_total (a i) 1 with hi|hi
      · linarith [show 0 ≤ a i ^ 4 by positivity]
      · linarith [pow_le_pow_right₀ hi (by decide : 1 ≤ 4)]
    · simp
  linarith


/-- For the paper's choice R² = k/16 and k = 2m+2, the remainder
coefficient is bounded by exp (-k/16). -/
lemma remainder_decay {m : ℕ} {R : ℝ} (radius : 16*R^2 = 2*(m:ℝ)+2) :
    remainder m R ≤ exp (-(R^2)) := by
  have ht := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
  rw [log_div one_ne_zero (by norm_num), log_one] at ht
  have hl : (1:ℝ)/2 ≤ log 2 := by linarith
  have hpow : exp (8*R^2) ≤ (2:ℝ)^(2*m+2) := by
    calc
      _ ≤ exp (((2*m+2 : ℕ) : ℝ) * log 2) := by
        apply exp_le_exp.mpr
        push_cast
        linarith [mul_le_mul_of_nonneg_left hl (show 0 ≤ 2*(m:ℝ) + 2 by positivity)]
      _ = _ := by rw [Real.exp_nat_mul, exp_log (by norm_num : (0:ℝ) < 2)]
  have h2 : 2*R^2 ≤ exp (R^2) := by
    have h := Real.sum_le_exp_of_nonneg (sq_nonneg R) 3
    norm_num [sum_range_succ, Nat.factorial] at h
    linarith [sq_nonneg (R^2 - 1)]
  unfold remainder
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  have h3 := mul_le_mul_of_nonneg_left hpow (exp_pos (-(R^2))).le
  rw [← exp_add, show -(R^2) + 8*R^2 = R^2 + 6*R^2 by ring, exp_add,
      pow_succ (2:ℝ) (2*m+1)] at h3
  linarith only [h3, mul_le_mul_of_nonneg_right h2 (exp_pos (6*R^2)).le]


/-- From directional moments and one radial moment to the centered log-MGF.
The explicit tail allowance τ can be taken to be
(1+R⁴)·2(n+l)^(l/2)/R^l for the radial estimate in the paper. -/
theorem truncated_log_mgf {w x a : ι → ℝ} {m l : ℕ} {R s ε M τ : ℝ}
    (hw : ∀ i, 0 ≤ w i) (mass : ∑ i, w i = 1) (hx : ∀ i, |x i| ≤ a i)
    (hs : 0 ≤ s) (hR : 0 < R) (radius : 16*R^2 = 2*(m:ℝ)+2)
    (hε : 0 ≤ ε) (hτ : 0 ≤ τ) (small : ε + τ ≤ R/2)
    (hl : 4 ≤ l) (radial : ∑ i, w i * a i ^ l ≤ M)
    (budget : (1 + R^4) * M / R^l ≤ τ)
    (mom : ∀ j : ℕ, 1 ≤ j → j ≤ 2*m+2 →
      |(∑ i, w i * x i ^ j) - gaussian j| ≤ ε) :
    let u := fun i => if R < a i then 0 else x i
    log (∑ i, w i * exp (s * (u i - ∑ j, w j * u j))) ≤
      (1 + 2*(ε * exp (3*R) + exp (-(R^2)) + (ε + τ)))*s^2/2 := by
  intro u
  have ha (i : ι) := (abs_nonneg _).trans (hx i)
  have tail := (fourth_tail hw ha hR hl radial).trans budget
  have h1 := (abs_le.mp (mom 1 le_rfl (by omega))).1
  norm_num [gaussian] at h1
  have hm := clipped_mean hw hx h1 tail
  have hu (i : ι) : |u i| ≤ R := by
    unfold u
    split_ifs with h
    · simpa using hR.le
    · exact (hx i).trans (le_of_not_gt h)
  have hc (i : ι) : u i = x i ∨ u i = 0 := by unfold u; split_ifs <;> simp
  have hd (j : ℕ) (hj : 2 ≤ j) (hj' : j ≤ 2*m+2) :
      ∑ i, w i * x i ^ j ≤ gaussian j + ε := by
    linarith only [(abs_le.mp (mom j (by omega) hj')).2]
  apply le_trans (log_mgf hw mass hs hR.le hε (add_nonneg hε hτ) small hu hc hm hd)
  linarith only [mul_le_mul_of_nonneg_right (remainder_decay radius) (sq_nonneg s)]

end Letters.Truncation
