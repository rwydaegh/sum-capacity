import Letters.Score
import Mathlib.Tactic.Abel
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.MeasureTheory.Group.Integral

/-!
# Entropy continuity for a finite coupling with continuous Gaussian noise

We use ordinary nats and the canonical volume of a finite dimensional real inner
product space. A coupling is a probability vector and two lists of values on the
same finite index set. Neither list has to be injective.
-/

noncomputable section

namespace Letters.Entropy

open MeasureTheory Finset
open scoped RealInnerProductSpace Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

section Gaussian

private def kernel (b : ℝ) (x : E) := Real.exp (-b * ‖x‖ ^ 2)

private def mass (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (b : ℝ) : ℝ := (Real.pi / b) ^ ((Module.finrank ℝ E : ℝ) / 2)

variable (E)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem mass_pos {b : ℝ} (hb : 0 < b) : 0 < mass E b :=
  Real.rpow_pos_of_pos (div_pos Real.pi_pos hb) _

private theorem integral_kernel {b : ℝ} (hb : 0 < b) :
    (∫ x : E, kernel b x) = mass E b :=
  GaussianFourier.integral_rexp_neg_mul_sq_norm hb

private theorem integrable_kernel {b : ℝ} (hb : 0 < b) :
    Integrable (kernel b : E → ℝ) :=
  Integrable.of_integral_ne_zero ((integral_kernel E hb).trans_ne (mass_pos E hb).ne')

variable {E}

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem tangent (b : ℝ) (x : E) :
    kernel 2⁻¹ x + (2⁻¹ - b) * (kernel 2⁻¹ x * ‖x‖ ^ 2) ≤ kernel b x := by
  have he := mul_le_mul_of_nonneg_left (Real.add_one_le_exp ((2⁻¹ - b) * ‖x‖ ^ 2))
    (Real.exp_pos (-(2 : ℝ)⁻¹ * ‖x‖ ^ 2)).le
  rw [← Real.exp_add, show -(2 : ℝ)⁻¹ * ‖x‖ ^ 2 + (2⁻¹ - b) * ‖x‖ ^ 2 =
    -b * ‖x‖ ^ 2 by ring] at he
  unfold kernel
  linarith

variable (E)

private theorem integrable_second :
    Integrable (fun x : E => kernel 2⁻¹ x * ‖x‖ ^ 2) := by
  refine ((integrable_kernel E (show (0 : ℝ) < 1 / 4 by norm_num)).const_mul 4).mono'
    (show Continuous (fun x : E => kernel 2⁻¹ x * ‖x‖ ^ 2) by unfold kernel; fun_prop).aestronglyMeasurable ?_
  filter_upwards with x
  have hk : 0 < kernel 2⁻¹ x := Real.exp_pos _
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hk.le (sq_nonneg _))]
  linarith [tangent (1 / 4) x]

/-- The tangent lower bound for the exponential gives a supporting line to the
Gaussian integral. Its slope at precision one determines the second moment. -/
private theorem integral_second :
    (∫ x : E, kernel 2⁻¹ x * ‖x‖ ^ 2) =
      (Module.finrank ℝ E : ℝ) * mass E 2⁻¹ := by
  let m := ∫ x : E, kernel 2⁻¹ x * ‖x‖ ^ 2
  have hh : (0 : ℝ) < 2⁻¹ := by norm_num
  have hmin : IsLocalMin (fun b => mass E b + b * m) 2⁻¹ := by
    filter_upwards [lt_mem_nhds hh] with b hb
    have hu := integral_mono
      ((integrable_kernel E hh).add ((integrable_second E).const_mul (2⁻¹ - b)))
      (integrable_kernel E hb) (tangent b)
    simp only [Pi.add_apply] at hu
    rw [integral_add (integrable_kernel E hh) ((integrable_second E).const_mul _),
      integral_const_mul, integral_kernel E hh, integral_kernel E hb] at hu
    change mass E 2⁻¹ + 2⁻¹ * m ≤ mass E b + b * m
    dsimp [m]
    linarith
  have hπ := div_pos Real.pi_pos hh
  have hd := ((hasDerivAt_const (2⁻¹ : ℝ) Real.pi).fun_div
    (hasDerivAt_id' (2⁻¹ : ℝ)) hh.ne').rpow_const
      (p := (Module.finrank ℝ E : ℝ) / 2) (Or.inl hπ.ne')
  have hz := hmin.hasDerivAt_eq_zero (hd.add ((hasDerivAt_id' (2⁻¹ : ℝ)).mul_const m))
  rw [Real.rpow_sub_one hπ.ne'] at hz
  change m = _
  unfold mass
  have hpi := Real.pi_pos.ne'
  field_simp at hz
  rw [show Real.pi / (2⁻¹ : ℝ) = 2 * Real.pi by ring]
  apply mul_left_cancel₀ hpi
  linarith

end Gaussian


/-- Probabilities of the finitely many coupling outcomes. -/
structure Law (ι : Type*) [Fintype ι] where
  prob : ι → ℝ
  nonneg : ∀ i, 0 ≤ prob i
  total : ∑ i, prob i = 1

variable {ι : Type*} [Fintype ι] (p : Law ι)

/-- Normalized weights include the common Gaussian constant. -/
def weight (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (i : ι) : ℝ :=
  p.prob i / mass E 2⁻¹

def atom (x : ι → E) (i : ι) (y : E) := Score.component 1 (weight p E i) (x i) y

def pdf (x : ι → E) (y : E) := Score.density 1 (weight p E) x y

def loss (x : ι → E) (y : E) := -Real.log (pdf p x y)

/-- Differential entropy of the continuously distributed observation. -/
def entropy (x : ι → E) : ℝ := ∫ y, pdf p x y * loss p x y

def cost (x z : ι → E) : ℝ := ∑ i, p.prob i * ‖x i - z i‖ ^ 2

section Density

variable (x : ι → E)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem atom_eq (i : ι) (y : E) :
    atom p x i y = weight p E i * kernel 2⁻¹ (y - x i) := by
  simp only [atom, Score.component, kernel, mul_one]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem weight_nonneg (i : ι) : 0 ≤ weight p E i :=
  div_nonneg (p.nonneg i) (mass_pos E (by norm_num)).le

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem sum_weight_pos : 0 < ∑ i, weight p E i := by
  unfold weight
  rw [← sum_div, p.total]
  exact div_pos zero_lt_one (mass_pos E (by norm_num))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem atom_nonneg (i : ι) (y : E) : 0 ≤ atom p x i y :=
  mul_nonneg (weight_nonneg p i) (Real.exp_pos _).le

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem pdf_pos (y : E) : 0 < pdf p x y :=
  Score.density_pos x y (weight_nonneg (E := E) p) (sum_weight_pos (E := E) p)

theorem integrable_atom (i : ι) : Integrable (atom p x i) := by
  simp_rw [show atom p x i = fun y => weight p E i * kernel 2⁻¹ (y - x i) from
    funext (atom_eq p x i)]
  exact ((integrable_kernel E (show (0 : ℝ) < 2⁻¹ by norm_num)).comp_sub_right (x i)).const_mul _

theorem integral_atom (i : ι) : (∫ y, atom p x i y) = p.prob i := by
  have hh : (0 : ℝ) < 2⁻¹ := by norm_num
  simp_rw [atom_eq]
  rw [integral_const_mul, integral_sub_right_eq_self (kernel 2⁻¹) (x i), integral_kernel E hh,
    weight, div_mul_cancel₀ _ (mass_pos E hh).ne']

theorem integrable_atom_second (i : ι) :
    Integrable (fun y => atom p x i y * ‖y - x i‖ ^ 2) := by
  simp_rw [atom_eq, mul_assoc]
  exact ((integrable_second E).comp_sub_right (x i)).const_mul _

theorem integral_atom_second (i : ι) :
    (∫ y, atom p x i y * ‖y - x i‖ ^ 2) = p.prob i * (Module.finrank ℝ E : ℝ) := by
  simp_rw [atom_eq, mul_assoc]
  rw [integral_const_mul, integral_sub_right_eq_self (fun y => kernel 2⁻¹ y * ‖y‖ ^ 2) (x i),
    integral_second E, mul_comm (Module.finrank ℝ E : ℝ), ← mul_assoc, weight,
    div_mul_cancel₀ _ (mass_pos E (by norm_num)).ne']

theorem integrable_pdf : Integrable (pdf p x) :=
  integrable_finsetSum univ (fun i _ => integrable_atom p x i)

theorem integral_pdf : (∫ y, pdf p x y) = 1 := by
  change (∫ y, ∑ i, atom p x i y) = 1
  rw [integral_finsetSum _ (fun i _ => integrable_atom p x i)]
  simp_rw [integral_atom]
  exact p.total

end Density


section CrossEntropy

variable (x z : ι → E)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem loss_lower (y : E) :
    -Real.log (∑ i, weight p E i) ≤ loss p z y := by
  apply neg_le_neg
  apply Real.log_le_log (pdf_pos p z y)
  apply sum_le_sum
  intro i _
  exact mul_le_of_le_one_right (weight_nonneg p i) (Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _)))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem loss_growth (a : E) :
    ∃ C : ℝ, ∀ y, |loss p z y| ≤ C + ‖y - a‖ ^ 2 := by
  let s := Score.negScore 1 (weight p E) z a
  refine ⟨|Real.log (∑ i, weight p E i)| + |loss p z a| + ‖s‖ ^ 2 / 2, fun y => ?_⟩
  apply abs_le.mpr
  constructor
  · refine le_trans ?_ (loss_lower p z y)
    linarith [le_abs_self (Real.log (∑ i, weight p E i)),
      abs_nonneg (loss p z a), sq_nonneg ‖s‖, sq_nonneg ‖y - a‖]
  · have hu := Score.negLog_add_le (v := 1) z a (weight_nonneg (E := E) p) (sum_weight_pos (E := E) p) (y - a)
    rw [add_comm a (y - a), sub_add_cancel, mul_one] at hu
    change loss p z y ≤ loss p z a + ⟪s, y - a⟫ + ‖y - a‖ ^ 2 / 2 at hu
    nlinarith [real_inner_le_norm s (y - a), sq_nonneg (‖s‖ - ‖y - a‖),
      le_abs_self (loss p z a), abs_nonneg (Real.log (∑ i, weight p E i))]

theorem integrable_atom_loss (i : ι) :
    Integrable (fun y => atom p x i y * loss p z y) := by
  obtain ⟨C, hC⟩ := loss_growth p z (x i)
  have hc : Continuous (loss p z) := continuous_iff_continuousAt.mpr fun y =>
    (Score.negLog_hasFDerivAt (v := 1) z y (weight_nonneg (E := E) p) (sum_weight_pos (E := E) p)).continuousAt
  refine (((integrable_atom p x i).mul_const C).add (integrable_atom_second p x i)).mono'
    ((integrable_atom p x i).aestronglyMeasurable.mul hc.aestronglyMeasurable) ?_
  filter_upwards with y
  simp only [Pi.add_apply, Real.norm_eq_abs, abs_mul, abs_of_nonneg (atom_nonneg p x i y)]
  simpa only [mul_add] using mul_le_mul_of_nonneg_left (hC y) (atom_nonneg p x i y)

theorem integrable_pdf_loss : Integrable (fun y => pdf p x y * loss p z y) := by
  change Integrable (fun y => (∑ i, atom p x i y) * loss p z y)
  simp_rw [sum_mul]
  exact integrable_finsetSum _ (fun i _ => integrable_atom_loss p x z i)

def cross (x z : ι → E) : ℝ := ∫ y, pdf p x y * loss p z y

theorem entropy_le_cross : entropy p x ≤ cross p x z := by
  have hpoint (y : E) :
      pdf p x y * loss p x y ≤ pdf p x y * loss p z y + (pdf p z y - pdf p x y) := by
    have hx := pdf_pos p x y
    have hz := pdf_pos p z y
    have hu := mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (div_pos hz hx)) hx.le
    rw [Real.log_div hz.ne' hx.ne', mul_sub, mul_sub, mul_div_cancel₀ _ hx.ne'] at hu
    unfold loss
    linarith
  have hu := integral_mono (integrable_pdf_loss p x x)
    ((integrable_pdf_loss p x z).add ((integrable_pdf p z).sub (integrable_pdf p x))) hpoint
  simp only [Pi.add_apply] at hu
  rw [integral_add (integrable_pdf_loss p x z) ((integrable_pdf p z).sub (integrable_pdf p x))] at hu
  simp only [Pi.sub_apply] at hu
  rw [
    integral_sub (integrable_pdf p z) (integrable_pdf p x), integral_pdf, integral_pdf,
    sub_self, add_zero] at hu
  exact hu

end CrossEntropy


section Translation

variable (x z : ι → E)

private def shiftedTerm (i : ι) (y : E) : ℝ :=
  atom p z i y * loss p z (y + (x i - z i))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem shiftedTerm_eq (i : ι) :
    shiftedTerm p x z i =
      fun y => atom p x i (y + (x i - z i)) * loss p z (y + (x i - z i)) := by
  ext y
  simp only [shiftedTerm, atom_eq]
  rw [show y + (x i - z i) - x i = y - z i by abel]

private theorem integrable_shiftedTerm (i : ι) : Integrable (shiftedTerm p x z i) := by
  rw [shiftedTerm_eq]
  exact (integrable_atom_loss p x z i).comp_add_right (x i - z i)

private def shifted (y : E) : ℝ := ∑ i, shiftedTerm p x z i y

private theorem integrable_shifted : Integrable (shifted p x z) :=
  integrable_finsetSum _ (fun i _ => integrable_shiftedTerm p x z i)

private theorem integral_shifted : (∫ y, shifted p x z y) = cross p x z := by
  change (∫ y, ∑ i, shiftedTerm p x z i y) = ∫ y, (∑ i, atom p x i y) * loss p z y
  simp_rw [sum_mul]
  rw [integral_finsetSum _ (fun i _ => integrable_shiftedTerm p x z i),
    integral_finsetSum _ (fun i _ => integrable_atom_loss p x z i)]
  apply sum_congr rfl
  intro i _
  rw [shiftedTerm_eq]
  exact integral_add_right_eq_self (fun y => atom p x i y * loss p z y) (x i - z i)

private def residual (y : E) : ℝ := ∑ i, atom p z i y * ‖y - z i‖ ^ 2

private theorem integrable_residual : Integrable (residual p z) :=
  integrable_finsetSum _ (fun i _ => integrable_atom_second p z i)

private theorem integral_residual : (∫ y, residual p z y) = (Module.finrank ℝ E : ℝ) := by
  unfold residual
  rw [integral_finsetSum _ (fun i _ => integrable_atom_second p z i)]
  simp_rw [integral_atom_second, ← sum_mul, p.total, one_mul]

private def displacement (y : E) : ℝ := ∑ i, atom p z i y * ‖x i - z i‖ ^ 2

private theorem integrable_displacement : Integrable (displacement p x z) :=
  integrable_finsetSum _ (fun i _ => (integrable_atom p z i).mul_const _)

private theorem integral_displacement : (∫ y, displacement p x z y) = cost p x z := by
  unfold displacement cost
  rw [integral_finsetSum _ (fun i _ => (integrable_atom p z i).mul_const (‖x i - z i‖ ^ 2))]
  simp_rw [integral_mul_const, integral_atom]

end Translation


section Estimate

variable (x z : ι → E)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem loss_bound (y d : E) {r : ℝ} (hr : 0 ≤ r) :
    2 * r * (loss p z (y + d) - loss p z y) ≤
      r ^ 2 * ‖Score.negScore 1 (weight p E) z y‖ ^ 2 + (1 + r) * ‖d‖ ^ 2 := by
  let s := Score.negScore 1 (weight p E) z y
  have h := Score.negLog_add_le (v := 1) z y (weight_nonneg (E := E) p) (sum_weight_pos (E := E) p) d
  rw [mul_one] at h
  change loss p z (y + d) ≤ loss p z y + ⟪s, d⟫ + ‖d‖ ^ 2 / 2 at h
  change _ ≤ r ^ 2 * ‖s‖ ^ 2 + _
  linarith only [mul_le_mul_of_nonneg_left h hr,
    mul_le_mul_of_nonneg_left (real_inner_le_norm s d) hr, sq_nonneg (r * ‖s‖ - ‖d‖)]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem pointwise (y : E) {r : ℝ} (hr : 0 ≤ r) :
    2 * r * (shifted p x z y - pdf p z y * loss p z y) ≤
      r ^ 2 * residual p z y + (1 + r) * displacement p x z y := by
  let s := Score.negScore 1 (weight p E) z y
  have hs : pdf p z y * ‖s‖ ^ 2 ≤ residual p z y := by
    simpa only [s, pdf, residual, atom, inv_one, one_smul] using
      Score.density_mul_score_sq_le (v := 1) z y (weight_nonneg (E := E) p) (sum_weight_pos (E := E) p)
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left hs (sq_nonneg r)) (le_refl ((1+r) * displacement p x z y)))
  change 2 * r * ((∑ i, shiftedTerm p x z i y) - (∑ i, atom p z i y) * loss p z y) ≤
    r ^ 2 * ((∑ i, atom p z i y) * ‖s‖ ^ 2) + (1 + r) * displacement p x z y
  unfold displacement
  simp only [sum_mul, ← sum_sub_distrib, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  have hb := mul_le_mul_of_nonneg_left (loss_bound p z y (x i - z i) hr) (atom_nonneg p z i y)
  unfold shiftedTerm
  dsimp only [s]
  linarith only [hb]

/-- Integrated quadratic estimate with a free Cauchy–Schwarz parameter. -/
theorem entropy_quadratic {r : ℝ} (hr : 0 ≤ r) :
    2 * r * (entropy p x - entropy p z) ≤
      r ^ 2 * (Module.finrank ℝ E : ℝ) + (1 + r) * cost p x z := by
  have hl := (integrable_shifted p x z).sub (integrable_pdf_loss p z z)
  have hu := integral_mono (hl.const_mul (2 * r))
    (((integrable_residual p z).const_mul (r ^ 2)).add
      ((integrable_displacement p x z).const_mul (1 + r))) (fun y => pointwise p x z y hr)
  simp only [Pi.add_apply, Pi.sub_apply] at hu
  rw [integral_const_mul, integral_sub (integrable_shifted p x z) (integrable_pdf_loss p z z),
    integral_shifted, integral_add ((integrable_residual p z).const_mul _)
      ((integrable_displacement p x z).const_mul _), integral_const_mul, integral_const_mul,
    integral_residual, integral_displacement] at hu
  exact le_trans (mul_le_mul_of_nonneg_left
    (sub_le_sub (entropy_le_cross p x z) (le_refl (entropy p z))) (by positivity)) hu

end Estimate


private theorem optimize {u n D : ℝ} (hn : 0 ≤ n) (hD : 0 ≤ D)
    (h : ∀ r : ℝ, 0 ≤ r → 2 * r * u ≤ r ^ 2 * n + (1 + r) * D) :
    u ≤ Real.sqrt n * Real.sqrt D + D / 2 := by
  let e := u - D / 2
  have hh (r : ℝ) (hr : 0 ≤ r) : 2 * r * e ≤ r ^ 2 * n + D := by
    dsimp [e]
    linarith only [h r hr]
  by_contra! hbad
  have hs : Real.sqrt n * Real.sqrt D < e := by dsimp [e]; linarith
  have hp := mul_nonneg (Real.sqrt_nonneg n) (Real.sqrt_nonneg D)
  have he := hp.trans_lt hs
  rcases hn.eq_or_lt with hzero | hn'
  · have hb := hh ((D + 1) / (2 * e)) (by positivity)
    rw [← hzero, mul_zero, zero_add] at hb
    field_simp at hb
    linarith
  · have hb := hh (e / n) (div_nonneg he.le hn)
    field_simp at hb
    have hc := mul_self_lt_mul_self hp hs
    rw [← sq, mul_pow, Real.sq_sqrt hn, Real.sq_sqrt hD] at hc
    nlinarith

/-- Gaussian entropy continuity for an arbitrary finite coupling and continuous
outputs. The Gaussian has covariance identity and the cost is mean squared error. -/
theorem entropy_continuity (x z : ι → E) :
    |entropy p x - entropy p z| ≤
      Real.sqrt (Module.finrank ℝ E) * Real.sqrt (cost p x z) + cost p x z / 2 := by
  have hc : 0 ≤ cost p x z :=
    sum_nonneg fun i _ => mul_nonneg (p.nonneg i) (sq_nonneg _)
  have hn : (0 : ℝ) ≤ Module.finrank ℝ E := by positivity
  have hf := optimize hn hc (fun _ hr => entropy_quadratic p x z hr)
  have he : cost p z x = cost p x z := by
    unfold cost
    exact sum_congr rfl fun i _ => by rw [norm_sub_rev (z i) (x i)]
  have hb := optimize hn hc (u := entropy p z - entropy p x) (fun _ hr => by
    rw [← he]
    exact entropy_quadratic p z x hr)
  exact abs_le.mpr ⟨by linarith, hf⟩


section Labels

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  (q : Ω → Law ι) (x z : Ω → ι → E)

/-- Condition on an arbitrary label. The conditional joint law has a finite
index set. Its weights and both lists may depend on the label. -/
theorem conditional_continuity
    (hx : Integrable (fun w => entropy (q w) (x w)) μ)
    (hz : Integrable (fun w => entropy (q w) (z w)) μ)
    (hc : Integrable (fun w => cost (q w) (x w) (z w)) μ) :
    |(∫ w, entropy (q w) (x w) ∂μ) - (∫ w, entropy (q w) (z w) ∂μ)| ≤
      Real.sqrt (Module.finrank ℝ E) * Real.sqrt (∫ w, cost (q w) (x w) (z w) ∂μ)
        + (∫ w, cost (q w) (x w) (z w) ∂μ) / 2 := by
  let D := fun w => cost (q w) (x w) (z w)
  let n : ℝ := Module.finrank ℝ E
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hd : 0 ≤ ∫ w, D w ∂μ :=
    integral_nonneg fun w => sum_nonneg fun i _ =>
      mul_nonneg ((q w).nonneg i) (sq_nonneg _)
  have bound (a b : Ω → ι → E)
      (ha : Integrable (fun w => entropy (q w) (a w)) μ)
      (hb : Integrable (fun w => entropy (q w) (b w)) μ)
      (he : ∀ w, cost (q w) (a w) (b w) = D w) :
      (∫ w, entropy (q w) (a w) ∂μ) - (∫ w, entropy (q w) (b w) ∂μ) ≤
        Real.sqrt n * Real.sqrt (∫ w, D w ∂μ) + (∫ w, D w ∂μ) / 2 := by
    refine optimize hn hd ?_
    intro r hr
    have hu := integral_mono ((ha.sub hb).const_mul (2 * r))
      ((integrable_const (μ := μ) (r ^ 2 * n)).add (hc.const_mul (1 + r))) (fun w => by
        have h := entropy_quadratic (q w) (a w) (b w) hr
        rw [he w] at h
        exact h)
    simp only [Pi.add_apply, Pi.sub_apply] at hu
    rw [integral_const_mul, integral_sub ha hb,
      integral_add (integrable_const _) (hc.const_mul _),
      integral_const, probReal_univ, one_smul, integral_const_mul] at hu
    exact hu
  have hf := bound x z hx hz (fun _ => rfl)
  have hr := bound z x hz hx (fun w => by
    unfold D cost
    exact sum_congr rfl fun i _ => by rw [norm_sub_rev (z w i) (x w i)])
  exact abs_le.mpr ⟨neg_le.mp (by rw [neg_sub]; exact hr), hf⟩

end Labels

end Letters.Entropy
