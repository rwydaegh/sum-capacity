import Letters.GaussianMoments
import Letters.Projection
import Letters.Radial
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# From directional moments to radial moments

Average the directional inequality over an auxiliary standard Gaussian vector.
For each fixed atom its projection has the one-dimensional Gaussian moments
scaled by the norm of the atom. The same scalar moment then cancels on both
sides. We compute the radial moments by differentiating the moment-generating
function of the squared norm.
-/

noncomputable section

namespace Letters.RadialMoment

open MeasureTheory ProbabilityTheory Finset Filter Real NormedSpace
open scoped RealInnerProductSpace Topology

/-- The order-2m moment of the norm in dimension d. -/
def radial (d m : ℕ) : ℝ := ∏ i ∈ range m, ((d : ℝ) + 2 * i)

theorem radial_succ (d m : ℕ) :
    radial d (m + 1) = radial d m * (d + 2 * (m : ℝ)) :=
  prod_range_succ _ _

theorem radial_le (d m : ℕ) : radial d m ≤ ((d : ℝ) + 2 * m) ^ m := by
  calc
    _ ≤ ∏ _i ∈ range m, ((d : ℝ) + 2 * m) := by
      apply prod_le_prod₀ (fun i _ => by positivity)
      intro i hi
      have h : (i : ℝ) ≤ m := by exact_mod_cast (mem_range.mp hi).le
      linarith
    _ = _ := by simp

section Gaussian

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private theorem mgf_sq {t : ℝ} (ht : t < 1 / 2) :
    mgf (fun x : E => ‖x‖ ^ 2) (stdGaussian E) t =
      (1 - 2 * t) ^ (-(Module.finrank ℝ E : ℝ) / 2) := by
  have hc : 0 < 1 - 2 * t := by linarith
  have h := Radial.normalized (E := E) hc
  let a := (Module.finrank ℝ E : ℝ) * log (1 - 2 * t) / 2
  have he (x : E) :
      ((Module.finrank ℝ E : ℝ) * log (1 - 2 * t) - (1 - 2 * t - 1) * ‖x‖ ^ 2) / 2 =
        a + t * ‖x‖ ^ 2 := by unfold a; ring
  simp only [he, Real.exp_add, integral_const_mul] at h
  rw [Real.rpow_def_of_pos hc, show log (1 - 2 * t) * (-(Module.finrank ℝ E : ℝ) / 2)
    = -a by unfold a; ring, Real.exp_neg]
  exact eq_inv_of_mul_eq_one_right h

private theorem zero_interior :
    0 ∈ interior (integrableExpSet (fun x : E => ‖x‖ ^ 2) (stdGaussian E)) := by
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)] with t ht
  change Integrable (fun x : E => Real.exp (t * ‖x‖ ^ 2)) (stdGaussian E)
  by_contra hn
  have h := mgf_sq E ht
  rw [mgf_undef hn] at h
  exact (Real.rpow_pos_of_pos (show 0 < 1 - 2 * t by linarith) _).ne h

private theorem deriv_mgf_sq (m : ℕ) {t : ℝ} (ht : t < 1 / 2) :
    iteratedDeriv m (mgf (fun x : E => ‖x‖ ^ 2) (stdGaussian E)) t =
      radial (Module.finrank ℝ E) m *
        (1 - 2 * t) ^ (-(Module.finrank ℝ E : ℝ) / 2 - m) := by
  induction m generalizing t with
  | zero => simp [radial, mgf_sq E ht]
  | succ m ih =>
    let d := Module.finrank ℝ E
    let p : ℝ := -(d : ℝ) / 2 - m
    have hc : 0 < 1 - 2 * t := by linarith
    have hd : HasDerivAt (fun y : ℝ => 1 - 2 * y) (-2) t := by
      simpa using ((hasDerivAt_id' t).const_mul 2).const_sub 1
    have hf := (hd.rpow_const (p := p) (Or.inl hc.ne')).const_mul (radial d m)
    have he : iteratedDeriv m (mgf (fun x : E => ‖x‖ ^ 2) (stdGaussian E)) =ᶠ[𝓝 t]
        fun y => radial d m * (1 - 2 * y) ^ p := by
      filter_upwards [gt_mem_nhds ht] with y hy using ih hy
    rw [iteratedDeriv_succ, he.deriv_eq, hf.deriv, radial_succ, Nat.cast_succ]
    rw [show -(Module.finrank ℝ E : ℝ) / 2 - ((m : ℝ) + 1) = p - 1 by unfold p d; ring]
    change radial d m * (-2 * p * _) = radial d m * ((d : ℝ) + 2 * m) * _
    rw [show -2 * p = (d : ℝ) + 2 * m by unfold p; ring, mul_assoc]

theorem gaussian_norm_moment (m : ℕ) :
    (∫ x : E, ‖x‖ ^ (2 * m) ∂stdGaussian E) = radial (Module.finrank ℝ E) m := by
  have h := deriv_mgf_sq E m (t := 0) (by norm_num)
  rw [iteratedDeriv_mgf_zero (zero_interior E)] at h
  simpa [pow_mul, Pi.pow_apply] using h

theorem integrable_norm_moment (m : ℕ) :
    Integrable (fun x : E => ‖x‖ ^ (2 * m)) (stdGaussian E) := by
  simpa only [pow_mul] using integrable_pow_of_mem_interior_integrableExpSet (zero_interior E) m

end Gaussian

open Truncation

theorem gaussian_even_ge_one (m : ℕ) : 1 ≤ gaussian (2 * m) := by
  induction m with
  | zero => norm_num [gaussian]
  | succ m ih =>
    rw [Nat.mul_succ, GaussianMoments.coeff]
    exact one_le_mul_of_one_le_of_one_le (by simp) ih

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- At each atom, the auxiliary Gaussian projection yields the same coefficient. -/
theorem projection_moment (x : E) (j : ℕ) :
    Integrable (fun g : E => ⟪g, x⟫ ^ j) (stdGaussian E) ∧
    (∫ g : E, ⟪g, x⟫ ^ j ∂stdGaussian E) = ‖x‖ ^ j * gaussian j := by
  by_cases hx : x = 0
  · subst x
    cases j with
    | zero => simp [gaussian]
    | succ j => simp
  have law : HasLaw (fun g : E => ⟪normalize x, g⟫) (gaussianReal 0 1) (stdGaussian E) :=
    Projection.fixed (norm_normalize hx) HasLaw.id
  have hi : Integrable (fun z : ℝ => z ^ j) (gaussianReal 0 1) :=
    integrable_pow_of_mem_interior_integrableExpSet (X := id) (by simp) j
  have he (g : E) : ⟪g, x⟫ ^ j = ‖x‖ ^ j * ⟪normalize x, g⟫ ^ j := by
    rw [← mul_pow, ← real_inner_smul_left, norm_smul_normalize, real_inner_comm]
  simp only [he, integral_const_mul]
  exact ⟨(law.integrable_comp hi).const_mul _,
    congrArg (‖x‖ ^ j * ·) ((law.integral_comp hi.aestronglyMeasurable).trans
      (GaussianMoments.standard j))⟩

variable {ι : Type*} [Fintype ι] {w : ι → ℝ} {x : ι → E}

/-- A multiplicative directional comparison transfers with the same factor. -/
theorem compare {m : ℕ} (hm : 0 < m) {C : ℝ}
    (mom : ∀ u : E, ‖u‖ = 1 →
      ∑ i, w i * ⟪u, x i⟫ ^ (2 * m) ≤ C * gaussian (2 * m)) :
    ∑ i, w i * ‖x i‖ ^ (2 * m) ≤ C * radial (Module.finrank ℝ E) m := by
  have hs (g : E) :
      ∑ i, w i * ⟪g, x i⟫ ^ (2 * m) ≤ C * gaussian (2 * m) * ‖g‖ ^ (2 * m) := by
    by_cases hg : g = 0
    · simp [hg, show 2 * m ≠ 0 by omega]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
      (mom (normalize g) (norm_normalize hg)) (pow_nonneg (norm_nonneg g) _))
    rw [sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_assoc, ← mul_pow, mul_comm ⟪normalize g, x i⟫, ← real_inner_smul_left,
      norm_smul_normalize]
  have hi (i : ι) (_ : i ∈ (univ : Finset ι)) :
      Integrable (fun g : E => w i * ⟪g, x i⟫ ^ (2 * m)) (stdGaussian E) :=
    (projection_moment (x i) (2 * m)).1.const_mul _
  have h := integral_mono (integrable_finsetSum _ hi)
    ((integrable_norm_moment E m).const_mul (C * gaussian (2 * m))) hs
  rw [integral_finsetSum _ hi, integral_const_mul, gaussian_norm_moment] at h
  simp only [integral_const_mul, (projection_moment _ _).2, ← mul_assoc, ← sum_mul] at h
  rw [mul_right_comm C] at h
  exact le_of_mul_le_mul_right h (lt_of_lt_of_le zero_lt_one (gaussian_even_ge_one m))

/-- The paper's radial estimate from an additive error at a single even degree. -/
theorem bound {m : ℕ} (hm : 0 < m) {ε : ℝ} (hε : ε ≤ 1)
    (mom : ∀ u : E, ‖u‖ = 1 →
      |(∑ i, w i * ⟪u, x i⟫ ^ (2 * m)) - gaussian (2 * m)| ≤ ε) :
    ∑ i, w i * ‖x i‖ ^ (2 * m) ≤ 2 * ((Module.finrank ℝ E : ℝ) + 2 * m) ^ m := by
  refine le_trans (compare hm (C := 2) ?_) (mul_le_mul_of_nonneg_left (radial_le _ _) (by norm_num))
  intro u hu
  linarith only [(abs_le.mp (mom u hu)).2, hε, gaussian_even_ge_one m]

/-- Uniform moment comparisons through degree k for the original finite law. -/
def Directions (w : ι → ℝ) (x : ι → E) (k : ℕ) (ε : ℝ) : Prop :=
  ∀ u : E, ‖u‖ = 1 → ∀ j : ℕ, 1 ≤ j → j ≤ k →
    |(∑ i, w i * ⟪u, x i⟫ ^ j) - gaussian j| ≤ ε

/-- All even orders through k, including the zeroth order. -/
theorem bound_even {k l : ℕ} {ε : ℝ} (mass : ∑ i, w i = 1) (hε : ε ≤ 1)
    (mom : Directions w x k ε) (hl : Even l) (hlk : l ≤ k) :
    ∑ i, w i * ‖x i‖ ^ l ≤ 2 * ((Module.finrank ℝ E : ℝ) + l) ^ (l / 2) := by
  obtain ⟨m, rfl⟩ := hl
  rw [← two_mul] at hlk ⊢
  by_cases hm : m = 0
  · norm_num [hm, mass]
  rw [show 2 * m / 2 = m by omega, Nat.cast_mul, Nat.cast_ofNat]
  exact bound (by omega) hε (fun u hu => mom u hu _ (by omega) hlk)

/-- The dimension and degree restrictions give a geometric tail budget. -/
theorem geometric_budget {d l : ℕ} {R : ℝ} (hR : 0 < R)
    (hd : (d : ℝ) ≤ R ^ 2 / 2) (hl : 2 * (l : ℝ) ≤ R ^ 2 / 4) :
    (1 + R ^ 4) * (2 * ((d : ℝ) + 2 * l) ^ l) / R ^ (2 * l) ≤
      2 * (1 + R ^ 4) * (3 / 4) ^ l := by
  rw [pow_mul, show (1 + R ^ 4) * (2 * ((d : ℝ) + 2 * l) ^ l) =
    2 * (1 + R ^ 4) * ((d : ℝ) + 2 * l) ^ l by ring, mul_div_assoc, ← div_pow]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply pow_le_pow_left₀ (by positivity)
  rw [div_le_iff₀ (by positivity)]
  linarith

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
private theorem inner_clip (u z : E) (R : ℝ) :
    ⟪u, if R < ‖z‖ then (0 : E) else z⟫ = if R < ‖z‖ then 0 else ⟪u, z⟫ := by
  split <;> simp

/-- A bound for the fourth-moment tail and the norm of the clipped mean.
Here 2l is the selected even degree. -/
theorem tail_and_mean {k l : ℕ} {R ε τ : ℝ} (hw : ∀ i, 0 ≤ w i)
    (hR : 0 < R) (hε₀ : 0 ≤ ε) (hε : ε ≤ 1) (hl : 4 ≤ 2 * l) (hlk : 2 * l ≤ k)
    (budget : (1 + R ^ 4) * (2 * ((Module.finrank ℝ E : ℝ) + 2 * l) ^ l) / R ^ (2 * l) ≤ τ)
    (mom : Directions w x k ε) :
    let y := fun i => if R < ‖x i‖ then (0 : E) else x i
    (∑ i, w i * (if R < ‖x i‖ then 1 + ‖x i‖ ^ 4 else 0)) ≤ τ ∧
      ‖∑ i, w i • y i‖ ≤ ε + τ := by
  intro y
  have hr := bound (w := w) (x := x) (m := l) (by omega) hε
    (fun u hu => mom u hu _ (by omega) hlk)
  have tail := (fourth_tail hw (fun i => norm_nonneg (x i)) hR hl hr).trans budget
  refine ⟨tail, ?_⟩
  let z := ∑ i, w i • y i
  have hτ : 0 ≤ τ := le_trans (sum_nonneg (fun i _ =>
    mul_nonneg (hw i) (by split <;> positivity))) tail
  by_cases hz : z = 0
  · change ‖z‖ ≤ ε + τ
    rw [hz, norm_zero]
    exact add_nonneg hε₀ hτ
  let u := -normalize z
  have hu : ‖u‖ = 1 := by rw [show u = -normalize z from rfl, norm_neg, norm_normalize hz]
  have first := (abs_le.mp (mom u hu 1 le_rfl (by omega))).1
  norm_num [gaussian] at first
  have hx (i : ι) : |⟪u, x i⟫| ≤ ‖x i‖ := by
    simpa [hu] using abs_real_inner_le_norm u (x i)
  have h := clipped_mean hw hx first tail
  have he : ⟪u, z⟫ = -‖z‖ := by
    rw [show u = -normalize z from rfl, inner_neg_left, NormedSpace.normalize, real_inner_smul_left,
      real_inner_self_eq_norm_sq, sq, inv_mul_cancel_left₀ (norm_ne_zero_iff.mpr hz)]
  have he' : ⟪u, z⟫ = ∑ i, w i * (if R < ‖x i‖ then 0 else ⟪u, x i⟫) := by
    simp only [z, y, inner_sum, real_inner_smul_right, inner_clip]
  rw [← he', he] at h
  exact neg_le_neg_iff.mp h

/-- The centered log-MGF estimate for every vector v, with no separate
radial moment hypothesis. Here the Taylor degree is 2m+2 and the degree
used for the radial tail is 2l. -/
theorem vector_log_mgf {m l : ℕ} {R ε τ : ℝ} (hw : ∀ i, 0 ≤ w i)
    (mass : ∑ i, w i = 1) (hR : 0 < R) (radius : 16 * R ^ 2 = 2 * (m : ℝ) + 2)
    (hε : 0 ≤ ε) (hε' : ε ≤ 1) (hτ : 0 ≤ τ) (small : ε + τ ≤ R / 2)
    (hl : 4 ≤ 2 * l) (hlk : 2 * l ≤ 2 * m + 2)
    (budget : (1 + R ^ 4) * (2 * ((Module.finrank ℝ E : ℝ) + 2 * l) ^ l) / R ^ (2 * l) ≤ τ)
    (mom : Directions w x (2 * m + 2) ε) (v : E) :
    let y := fun i => if R < ‖x i‖ then (0 : E) else x i
    log (∑ i, w i * Real.exp ⟪v, y i - ∑ j, w j • y j⟫) ≤
      (1 + 2 * (ε * Real.exp (3 * R) + Real.exp (-(R ^ 2)) + (ε + τ))) * ‖v‖ ^ 2 / 2 := by
  intro y
  by_cases hv : v = 0
  · simp [hv, mass]
  have hu := norm_normalize hv
  have hx (i : ι) : |⟪normalize v, x i⟫| ≤ ‖x i‖ := by
    simpa [hu] using abs_real_inner_le_norm (normalize v) (x i)
  have hr := bound (w := w) (x := x) (m := l) (by omega) hε'
    (fun u hu => mom u hu _ (by omega) hlk)
  have h := truncated_log_mgf hw mass hx (norm_nonneg v) hR radius hε hτ small hl hr budget
    (mom (normalize v) hu)
  have he (z : E) : ⟪v, z⟫ = ‖v‖ * ⟪normalize v, z⟫ := by
    rw [← real_inner_smul_left, norm_smul_normalize]
  simp only [he, inner_sub_right, inner_sum, real_inner_smul_right, y, inner_clip]
  exact h

private theorem two_pow_le_exp (n : ℕ) : (2 : ℝ) ^ n ≤ Real.exp n := by
  have he : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp 1]
  simpa only [← Real.exp_nat_mul, mul_one] using pow_le_pow_left₀ (by norm_num) he n

/-- Absorb the polynomial factor in the geometric estimate. -/
theorem geometric_decay {l : ℕ} {R : ℝ} (hR : 4096 ≤ R ^ 2)
    (hl : R ^ 2 / 16 ≤ (l : ℝ)) :
    2 * (1 + R ^ 4) * (3 / 4) ^ l ≤ Real.exp (-(R ^ 2) / 128) := by
  have hp : 2 * R ^ 2 ≤ Real.exp (11 + R ^ 2 / 1024) := by
    have hc : (2048 : ℝ) ≤ Real.exp 11 := by
      have h := two_pow_le_exp 11
      norm_num at h
      exact h
    have ht : R ^ 2 / 1024 ≤ Real.exp (R ^ 2 / 1024) := by
      linarith only [Real.add_one_le_exp (R ^ 2 / 1024)]
    rw [Real.exp_add]
    linarith only [mul_le_mul hc ht (by positivity) (Real.exp_pos _).le]
  have hpoly : 2 * (1 + R ^ 4) ≤ Real.exp (R ^ 2 / 128) := by
    calc
      _ ≤ (2 * R ^ 2) ^ 2 := by nlinarith only [hR, sq_nonneg (R ^ 2 - 1)]
      _ ≤ Real.exp (11 + R ^ 2 / 1024) ^ 2 := pow_le_pow_left₀ (by positivity) hp 2
      _ ≤ _ := by
        rw [sq, ← Real.exp_add, Real.exp_le_exp]
        linarith
  have hgeom : (3 / 4 : ℝ) ^ l ≤ Real.exp (-(l : ℝ) / 4) := by
    have ht : (3 / 4 : ℝ) ≤ Real.exp (-1 / 4) := by
      linarith only [Real.add_one_le_exp (-1 / 4)]
    apply le_trans (pow_le_pow_left₀ (by norm_num) ht l)
    rw [← Real.exp_nat_mul, Real.exp_le_exp]
    linarith
  apply le_trans (mul_le_mul hpoly hgeom (by positivity) (Real.exp_pos _).le)
  rw [← Real.exp_add, Real.exp_le_exp]
  linarith

/-- Explicit constants for both estimates inside the ball. We use the
largest even order at most R²/4, namely 2⌊k/128⌋. At a fixed k the required
upper bound on the moment error is a positive constant. -/
theorem inside_ball {k : ℕ} {ε : ℝ} (hw : ∀ i, 0 ≤ w i) (mass : ∑ i, w i = 1)
    (heven : Even k) (hk : 65536 ≤ k) (hd : 32 * Module.finrank ℝ E ≤ k)
    (hε : 0 ≤ ε) (herr : ε ≤ Real.exp (-(k : ℝ) / 16))
    (mom : Directions w x k ε) :
    let R := √(k : ℝ) / 4
    let y := fun i => if R < ‖x i‖ then (0 : E) else x i
    (∑ i, w i * (if R < ‖x i‖ then 1 + ‖x i‖ ^ 4 else 0)) +
      ‖∑ i, w i • y i‖ ≤ Real.exp (-(k : ℝ) / 4096) ∧
    ∀ v : E, log (∑ i, w i * Real.exp ⟪v, y i - ∑ j, w j • y j⟫) ≤
      (1 + Real.exp (-(k : ℝ) / 4096)) * ‖v‖ ^ 2 / 2 := by
  intro R y
  let l := k / 128
  let m := k / 2 - 1
  let τ := Real.exp (-(R ^ 2) / 128)
  have he : k = 2 * m + 2 := by
    unfold m
    obtain ⟨a, ha⟩ := heven
    omega
  have hR : 0 < R := by unfold R; positivity
  have hRk : 16 * R ^ 2 = (k : ℝ) := by
    unfold R
    rw [div_pow, Real.sq_sqrt (by positivity)]
    ring
  have hR2 : 4096 ≤ R ^ 2 := by
    have hk' : (65536 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hR' : 64 ≤ R := by nlinarith
  have hl : 4 ≤ 2 * l := by unfold l; omega
  have hlk : 2 * l ≤ k := by unfold l; omega
  have hd' : (Module.finrank ℝ E : ℝ) ≤ R ^ 2 / 2 := by
    have h : 32 * (Module.finrank ℝ E : ℝ) ≤ k := by exact_mod_cast hd
    linarith
  have hl₁ : 2 * (l : ℝ) ≤ R ^ 2 / 4 := by
    have h : 128 * (l : ℝ) ≤ k := by exact_mod_cast (show 128 * l ≤ k by unfold l; omega)
    linarith
  have hl₂ : R ^ 2 / 16 ≤ (l : ℝ) := by
    have h : (k : ℝ) ≤ 256 * l := by exact_mod_cast (show k ≤ 256 * l by unfold l; omega)
    linarith
  have budget := (geometric_budget hR hd' hl₁).trans (geometric_decay hR2 hl₂)
  have hτ : 0 ≤ τ := (Real.exp_pos _).le
  have hτ' : τ ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hrem : Real.exp (-(R ^ 2)) ≤ τ := Real.exp_le_exp.mpr (by linarith)
  have he₁ : ε ≤ τ := herr.trans ((Real.exp_le_exp.mpr (by linarith)).trans hrem)
  have he₂ : ε * Real.exp (3 * R) ≤ τ := by
    apply le_trans (mul_le_mul_of_nonneg_right herr (Real.exp_pos _).le)
    unfold τ
    rw [← Real.exp_add, Real.exp_le_exp]
    nlinarith
  have hfinal : 8 * τ ≤ Real.exp (-(k : ℝ) / 4096) := by
    have hc : (8 : ℝ) ≤ Real.exp 3 := by
      have h := two_pow_le_exp 3
      norm_num at h
      exact h
    apply le_trans (mul_le_mul_of_nonneg_right hc hτ)
    unfold τ
    rw [← Real.exp_add, Real.exp_le_exp]
    linarith
  have he' := he₁.trans hτ'
  constructor
  · obtain ⟨ht, hm⟩ := tail_and_mean hw hR hε he' hl hlk budget mom
    exact (add_le_add ht hm).trans (by linarith only [he₁, hτ, hfinal])
  intro v
  have radius : 16 * R ^ 2 = 2 * (m : ℝ) + 2 := by
    rw [hRk]
    exact_mod_cast he
  rw [he] at hlk mom
  apply le_trans (vector_log_mgf hw mass hR radius hε he' hτ (by linarith) hl hlk budget mom v)
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  linarith only [he₁, he₂, hrem, hfinal]

end Letters.RadialMoment
