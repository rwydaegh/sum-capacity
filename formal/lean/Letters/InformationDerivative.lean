import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Prod
import Letters.Empirical
import Letters.MixtureFisher
import Letters.TwoObservations
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Gaussian information derivative for a finite input alphabet

We differentiate in all the centers at once. In each summand in the entropy,
keep the Gaussian noise fixed while moving the observation and every center.
The two terms produced by this translation give exactly the centered error
in the posterior mean. No integration by parts is needed.
-/

noncomputable section
namespace Letters.InformationDerivative

open MeasureTheory Entropy Finset
open scoped RealInnerProductSpace Topology

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p : Law ι) (z x : ι → E)

def post (y : E) (i : ι) := atom p z i y / pdf p z y

theorem post_nonneg (y : E) (i : ι) : 0 ≤ post p z y i :=
  div_nonneg (atom_nonneg p z i y) (pdf_pos p z y).le

theorem post_sum (y : E) : ∑ i, post p z y i = 1 := by
  unfold post
  rw [← sum_div]
  exact div_self (pdf_pos p z y).ne'

theorem pdf_post (y : E) (i : ι) : pdf p z y * post p z y i = atom p z i y :=
  mul_div_cancel₀ _ (pdf_pos p z y).ne'

private def moved (x : ι → E) (i : ι) (y : E) := y - z i + x i

private def term (x : ι → E) (y : E) := ∑ i, atom p z i y * loss p x (moved z x i y)

private def stepMap (i j : ι) : (ι → E) →L[ℝ] E :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => E) i -
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => E) j

private def localMap (i : ι) (y : E) : (ι → E) →L[ℝ] ℝ :=
  ∑ j, post p x (moved z x i y) j •
    (innerSL ℝ (moved z x i y - x j)).comp (stepMap i j)

private def derivMap (x : ι → E) (y : E) : (ι → E) →L[ℝ] ℝ :=
  ∑ i, atom p z i y • localMap p z x i y

private theorem component_deriv (i j : ι) (y : E) :
    HasFDerivAt (fun w => atom p w j (moved z w i y))
      ((-atom p x j (moved z x i y)) •
        (innerSL ℝ (moved z x i y - x j)).comp (stepMap i j)) x := by
  have hd : HasFDerivAt (fun w => moved z w i y - w j) (stepMap i j) x :=
    (((hasFDerivAt_apply (𝕜 := ℝ) i x).const_add (y - z i)).sub
      (hasFDerivAt_apply (𝕜 := ℝ) j x))
  convert! ((hd.norm_sq.const_mul (-(2 * (1 : ℝ))⁻¹)).exp.const_mul (weight p E j)) using 1
  ext h
  simp only [atom, Score.component, smul_apply, two_smul, add_apply,
    ContinuousLinearMap.comp_apply, innerSL_apply_apply, smul_eq_mul]
  ring

private theorem local_deriv (i : ι) (y : E) :
    HasFDerivAt (fun w => loss p w (moved z w i y)) (localMap p z x i y) x := by
  have hd : HasFDerivAt (fun w => pdf p w (moved z w i y))
      (∑ j, (-atom p x j (moved z x i y)) •
        (innerSL ℝ (moved z x i y - x j)).comp (stepMap i j)) x :=
    HasFDerivAt.fun_sum fun j _ => component_deriv p z x i j y
  convert! (hd.log (pdf_pos _ _ _).ne').neg using 1
  ext h
  simp only [localMap, post, sum_apply, smul_apply, neg_apply, smul_eq_mul,
    mul_sum, ← sum_neg_distrib]
  apply sum_congr rfl
  intro j _
  ring

private theorem term_deriv (y : E) :
    HasFDerivAt (fun w => term p z w y) (derivMap p z x y) x :=
  HasFDerivAt.fun_sum fun i _ => (local_deriv p z x i y).const_mul _

private theorem local_apply (i : ι) (y : E) (h : ι → E) :
    localMap p z x i y h =
      ∑ j, post p x (moved z x i y) j * ⟪moved z x i y - x j, h i - h j⟫ := by
  simp only [localMap, stepMap, sum_apply, smul_apply, smul_eq_mul,
    ContinuousLinearMap.comp_apply, innerSL_apply_apply, sub_apply,
    ContinuousLinearMap.proj_apply]

private theorem local_bound (i : ι) (y : E) (hx : ‖x‖ ≤ ‖z‖ + 1) :
    ‖localMap p z x i y‖ ≤ (‖y - z i‖ ^ 2 + (2 * ‖z‖ + 3)) * 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h => ?_
  rw [local_apply]
  refine (norm_sum_le _ _).trans ?_
  have hu (j : ι) : ‖moved z x i y - x j‖ ≤ ‖y - z i‖ ^ 2 + (2 * ‖z‖ + 3) := by
    refine (norm_sub_le _ _).trans ?_
    unfold moved
    nlinarith [norm_add_le (y - z i) (x i), norm_le_pi_norm x i, norm_le_pi_norm x j,
      sq_nonneg (‖y - z i‖ - 1 / 2)]
  have hv (j : ι) : ‖h i - h j‖ ≤ 2 * ‖h‖ := by
    linarith [norm_sub_le (h i) (h j), norm_le_pi_norm h i, norm_le_pi_norm h j]
  let C := (‖y - z i‖ ^ 2 + (2 * ‖z‖ + 3)) * 2
  calc
    _ ≤ ∑ j, post p x (moved z x i y) j * (C * ‖h‖) := by
      refine sum_le_sum fun j _ => ?_
      rw [norm_mul, Real.norm_of_nonneg (post_nonneg _ _ _ _)]
      refine mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans ?_) (post_nonneg _ _ _ _)
      unfold C
      rw [mul_assoc]
      exact mul_le_mul (hu j) (hv j) (norm_nonneg _) (by positivity)
    _ = _ := by rw [← sum_mul, post_sum, one_mul]


private def envelope (y : E) :=
  ∑ i, atom p z i y * ((‖y - z i‖ ^ 2 + (2 * ‖z‖ + 3)) * 2)

private theorem map_norm {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (a : ℝ) (L : H →L[ℝ] ℝ) : ‖a • L‖ = ‖a‖ * ‖L‖ :=
  norm_smul _ _

private theorem derivMap_bound (y : E) (hx : ‖x‖ ≤ ‖z‖ + 1) :
    ‖derivMap p z x y‖ ≤ envelope p z y := by
  unfold derivMap envelope
  refine (norm_sum_le univ (fun i => atom p z i y • localMap p z x i y)).trans ?_
  refine sum_le_sum fun i _ => ?_
  rw [map_norm, Real.norm_of_nonneg (atom_nonneg _ _ _ _)]
  exact mul_le_mul_of_nonneg_left (local_bound p z x i y hx) (atom_nonneg _ _ _ _)

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private theorem envelope_int : Integrable (envelope p z) := by
  unfold envelope
  refine integrable_finsetSum _ fun i _ => ?_
  have he (y : E) : atom p z i y * ((‖y - z i‖ ^ 2 + (2 * ‖z‖ + 3)) * 2) =
      (atom p z i y * ‖y - z i‖ ^ 2 + atom p z i y * (2 * ‖z‖ + 3)) * 2 := by ring
  simp_rw [he]
  exact ((integrable_atom_second p z i).add
    ((integrable_atom p z i).mul_const (2 * ‖z‖ + 3))).mul_const 2

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem shifted_eq (i : ι) (y : E) :
    atom p z i y * loss p x (moved z x i y) =
      atom p x i (y + (x i - z i)) * loss p x (y + (x i - z i)) := by
  rw [show moved z x i y = y + (x i - z i) by unfold moved; abel]
  simp only [atom, Score.component, show y + (x i - z i) - x i = y - z i by abel]

private theorem shifted_int (i : ι) :
    Integrable (fun y => atom p z i y * loss p x (moved z x i y)) := by
  simp_rw [shifted_eq]
  exact (integrable_atom_loss p x x i).comp_add_right (x i - z i)

private theorem term_int : Integrable (term p z x) :=
  integrable_finsetSum _ fun i _ => shifted_int p z x i

private theorem term_integral : (∫ y, term p z x y) = entropy p x := by
  change (∫ y, ∑ i, atom p z i y * loss p x (moved z x i y)) =
    ∫ y, (∑ i, atom p x i y) * loss p x y
  simp_rw [sum_mul]
  rw [integral_finsetSum _ (fun i _ => shifted_int p z x i),
    integral_finsetSum _ (fun i _ => integrable_atom_loss p x x i)]
  refine sum_congr rfl fun i _ => ?_
  simp_rw [shifted_eq]
  exact integral_add_right_eq_self (fun y => atom p x i y * loss p x y) (x i - z i)

private theorem derivMap_meas : AEStronglyMeasurable (derivMap p z z) volume := by
  apply Continuous.aestronglyMeasurable
  rw [continuous_clm_apply]
  intro h
  simp only [derivMap, sum_apply, smul_apply, smul_eq_mul, local_apply]
  have ha (j : ι) : Continuous (atom p z j) := by unfold atom Score.component; fun_prop
  have hp : Continuous (pdf p z) := continuous_finsetSum _ fun j _ => ha j
  have hpost (j : ι) : Continuous (fun y => post p z y j) :=
    (ha j).div hp fun y => (pdf_pos _ _ _).ne'
  simp only [moved, sub_add_cancel]
  fun_prop

private theorem apply_integrals {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (F : E → H →L[ℝ] ℝ) (hF : AEStronglyMeasurable F volume)
    (hB : ∀ y, ‖F y‖ ≤ envelope p z y) (h : H) :
    Integrable (fun y => F y h) ∧ (∫ y, F y h) = (∫ y, F y) h := by
  have hi : Integrable F := (envelope_int p z).mono' hF (Filter.Eventually.of_forall hB)
  exact ⟨hi.apply_continuousLinearMap h, (ContinuousLinearMap.integral_apply hi h).symm⟩

private theorem entropy_deriv_map :
    HasFDerivAt (entropy p) (∫ y, derivMap p z z y) z := by
  have hd := hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := term p z) (F' := derivMap p z) (Metric.ball_mem_nhds z zero_lt_one)
    (Filter.Eventually.of_forall fun w => (term_int p z w).aestronglyMeasurable)
    (term_int p z z) (derivMap_meas p z)
    (Filter.Eventually.of_forall fun y w hw => derivMap_bound p z w y (by
      rw [Metric.mem_ball, dist_eq_norm] at hw
      linarith [norm_le_norm_sub_add w z]))
    (envelope_int p z)
    (Filter.Eventually.of_forall fun y w _ => term_deriv p z w y)
  simp_rw [term_integral] at hd
  exact hd

/-- Conditional mean of any function on the finite input alphabet. -/
def mean (y : E) (u : ι → E) := ∑ i, post p z y i • u i

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem average_identity (y : E) (h : ι → E) (k : E) :
    derivMap p z z y h = pdf p z y *
      ∑ i, post p z y i * ⟪z i - mean p z y z, h i - k⟫ := by
  let c := ∑ j, post p z y j * ⟪y - z j, h j - k⟫
  have ha (i : ι) : localMap p z z i y h = ⟪y - mean p z y z, h i - k⟫ - c := by
    rw [local_apply]
    have hb (j : ι) : h i - h j = (h i - k) - (h j - k) := by abel
    simp only [moved, sub_add_cancel, hb, inner_sub_right, mul_sub, sum_sub_distrib]
    congr 1
    · simp only [mean, inner_sub_left, sum_inner, real_inner_smul_left, mul_sub,
        sum_sub_distrib, ← sum_mul, post_sum, one_mul]
    · simp only [c, inner_sub_right, mul_sub, sum_sub_distrib]
  have hw (i : ι) : atom p z i y = pdf p z y * post p z y i := (pdf_post _ _ _ _).symm
  simp only [derivMap, sum_apply, smul_apply, smul_eq_mul, ha, hw, mul_assoc, ← mul_sum]
  congr 1
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, post_sum, one_mul, c]
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_sub, ← inner_sub_left]
  congr 2
  abel

/-- Smoothness in all centers, including repeated centers and zero-mass atoms. -/
theorem differentiable_entropy : Differentiable ℝ (entropy p : (ι → E) → ℝ) :=
  fun w => (entropy_deriv_map p w).differentiableAt

/-- The derivative along a curve of centers is the expected posterior
cross-covariance with the velocity. The posterior centering of the velocity
can be replaced with any function of the output. -/
theorem entropy_derivative {u : ℝ → ι → E} {h : ι → E} {s : ℝ}
    (hu : HasDerivAt u h s) (k : E → E) :
    let f := fun y => pdf p (u s) y *
      ∑ i, post p (u s) y i * ⟪u s i - mean p (u s) y (u s), h i - k y⟫
    Integrable f ∧ HasDerivAt (fun t => entropy p (u t)) (∫ y, f y) s := by
  have he (y : E) := average_identity p (u s) y h (k y)
  dsimp only
  simp_rw [← he]
  obtain ⟨hi, hv⟩ := apply_integrals p (u s) (derivMap p (u s) (u s))
    (derivMap_meas p (u s)) (fun y => derivMap_bound p (u s) (u s) y (by linarith)) h
  rw [hv]
  exact ⟨hi, (entropy_deriv_map p (u s)).comp_hasDerivAt s hu⟩


open ShiftLaw

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem score_eq (y : E) : score p z y = y - mean p z y z := by
  change (∑ i, post p z y i • ((1 : ℝ)⁻¹ • (y - z i))) = _
  simp only [inv_one, one_smul, smul_sub, sum_sub_distrib, ← sum_smul, post_sum, mean]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem posterior_variance (y : E) :
    pdf p z y * (∑ i, post p z y i * ‖z i - mean p z y z‖ ^ 2) =
      (∑ i, atom p z i y * ‖y - z i‖ ^ 2) - pdf p z y * ‖score p z y‖ ^ 2 := by
  have hw (i : ι) : 0 ≤ weight p E i := by
    simpa [atom, Score.component] using atom_nonneg p (fun _ => (0 : E)) i 0
  have ht : 0 < ∑ i, weight p E i := by
    simpa [Entropy.pdf, Score.density, Score.component] using pdf_pos p (fun _ => (0 : E)) 0
  have hh := Score.score_sq_decomposition (v := 1) z y hw ht
  change (∑ i, post p z y i * ‖(1 : ℝ)⁻¹ • (y - z i)‖ ^ 2) =
    ‖score p z y‖ ^ 2 + ∑ i, post p z y i * ‖(1 : ℝ)⁻¹ • (y - z i) - score p z y‖ ^ 2 at hh
  have he (i : ι) : ‖y - z i - score p z y‖ = ‖z i - mean p z y z‖ := by
    rw [score_eq, show y - z i - (y - mean p z y z) = mean p z y z - z i by abel,
      norm_sub_rev]
  simp only [inv_one, one_smul, he] at hh
  rw [show (∑ i, post p z y i * ‖z i - mean p z y z‖ ^ 2) =
    (∑ i, post p z y i * ‖y - z i‖ ^ 2) - ‖score p z y‖ ^ 2 by linarith only [hh], mul_sub]
  congr 1
  simp only [mul_sum, ← mul_assoc, pdf_post]

/-- The entropy difference in ordinary nats at signal precision `s`. -/
def information (s : ℝ) := entropy p (Real.sqrt s • z) - entropy p (0 : ι → E)

/-- The finite-alphabet Gaussian information derivative, with the Fisher trace
taken in units where the noise variance is one. -/
theorem information_derivative {s : ℝ} (hs : 0 < s) :
    HasDerivAt (information p z)
      (((Module.finrank ℝ E : ℝ) - fisher p (Real.sqrt s • z)) / (2 * s)) s := by
  let w := Real.sqrt s • z
  have hu : HasDerivAt (fun t => Real.sqrt t • z) ((2 * s)⁻¹ • w) s := by
    convert! (Real.hasDerivAt_sqrt hs.ne').smul_const z using 1
    unfold w
    rw [smul_smul]
    congr 1
    have hr := Real.sqrt_pos.mpr hs
    field_simp
    rw [Real.sq_sqrt hs.le]
  have hd := (entropy_derivative p hu (fun y => (2 * s)⁻¹ • mean p w y w)).2
  have he (y : E) : pdf p w y * (∑ i, post p w y i *
      ⟪w i - mean p w y w, ((2 * s)⁻¹ • w) i - (2 * s)⁻¹ • mean p w y w⟫) =
      ((∑ i, atom p w i y * ‖y - w i‖ ^ 2) - pdf p w y * ‖score p w y‖ ^ 2) / (2 * s) := by
    rw [← posterior_variance]
    simp only [Pi.smul_apply, ← smul_sub, real_inner_smul_right,
      real_inner_self_eq_norm_sq, div_eq_mul_inv, mul_sum, sum_mul]
    refine sum_congr rfl fun i _ => ?_
    ring
  change HasDerivAt _ (∫ y, pdf p w y * ∑ i, post p w y i *
    ⟪w i - mean p w y w, ((2 * s)⁻¹ • w) i - (2 * s)⁻¹ • mean p w y w⟫) s at hd
  simp_rw [he] at hd
  rw [integral_div, integral_sub (integrable_finsetSum _ fun i _ => integrable_atom_second p w i)
    (integrable_fisher p w), integral_finsetSum _ (fun i _ => integrable_atom_second p w i)] at hd
  simp_rw [integral_atom_second, ← sum_mul, p.total, one_mul] at hd
  exact hd.sub_const (entropy p (0 : ι → E))


/-- Law of the output under additive standard Gaussian noise. -/
def output := Empirical.output volume (pdf p z)

theorem output_probability : IsProbabilityMeasure (output p z) :=
  Empirical.output_probability (fun y => (pdf_pos p z y).le) (integral_pdf p z)

omit [FiniteDimensional ℝ E] in
private theorem measurable_pdf : Measurable (pdf p z) := by
  apply Continuous.measurable
  change Continuous (fun y => ∑ i, atom p z i y)
  exact continuous_finsetSum _ fun i _ => by unfold atom Score.component; fun_prop

theorem integral_output (f : E → ℝ) :
    (∫ y, f y ∂output p z) = ∫ y, pdf p z y * f y := by
  rw [output, Empirical.output, integral_withDensity_eq_integral_toReal_smul
    (measurable_pdf p z).ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (pdf_pos p z _).le, smul_eq_mul]

theorem integrable_output (f : E → ℝ) :
    Integrable f (output p z) ↔ Integrable (fun y => pdf p z y * f y) := by
  rw [output, Empirical.output, integrable_withDensity_iff_integrable_smul'
    (measurable_pdf p z).ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (pdf_pos p z _).le, smul_eq_mul]

def variance (a : ι → E) (y : E) :=
  ∑ i, post p z y i * ‖a i - mean p z y a‖ ^ 2

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem ortho_identity (a b : ι → E) (hab : ∀ i j, ⟪b i, a j⟫ = 0)
    (y : E) (i : ι) {s : ℝ} (hs : 0 < s) :
    let w := Real.sqrt s • a + b
    ⟪w i - mean p w y w, ((1 / (2 * Real.sqrt s)) • a) i -
      (1 / (2 * Real.sqrt s)) • mean p w y a⟫ = ‖a i - mean p w y a‖ ^ 2 / 2 := by
  intro w
  have hm : mean p w y w = Real.sqrt s • mean p w y a + mean p w y b := by
    change (∑ j, post p w y j • (Real.sqrt s • a j + b j)) = _
    simp only [mean, smul_add, sum_add_distrib, Finset.smul_sum,
      smul_comm (Real.sqrt s) (post p w y _)]
  have he : w i - mean p w y w =
      Real.sqrt s • (a i - mean p w y a) + (b i - mean p w y b) := by
    rw [hm, smul_sub]
    change Real.sqrt s • a i + b i - _ = _
    abel
  have hz : ⟪b i - mean p w y b, a i - mean p w y a⟫ = 0 := by
    simp only [mean, inner_sub_left, inner_sub_right, sum_inner, inner_sum,
      real_inner_smul_left, real_inner_smul_right, hab, mul_zero, sum_const_zero, sub_zero]
  rw [he, Pi.smul_apply, ← smul_sub, real_inner_smul_right, inner_add_left,
    real_inner_smul_left, hz, real_inner_self_eq_norm_sq]
  have hr := Real.sqrt_pos.mpr hs
  field_simp
  ring

/-- Differentiate one precision while keeping an independent observation
of the same finite input fixed. The two signals occupy orthogonal blocks. -/
theorem orthogonal_derivative (a b : ι → E) (hab : ∀ i j, ⟪b i, a j⟫ = 0)
    {s : ℝ} (hs : 0 < s) :
    let w := Real.sqrt s • a + b
    Integrable (variance p w a) (output p w) ∧
    HasDerivAt (fun t => entropy p (Real.sqrt t • a + b))
      ((∫ y, variance p w a y ∂output p w) / 2) s := by
  intro w
  have hu := ((Real.hasDerivAt_sqrt hs.ne').smul_const a).add_const b
  have hd := entropy_derivative p hu (fun y => (1 / (2 * Real.sqrt s)) • mean p w y a)
  have he (y : E) :
      pdf p w y * (∑ i, post p w y i *
        ⟪w i - mean p w y w, ((1 / (2 * Real.sqrt s)) • a) i -
          (1 / (2 * Real.sqrt s)) • mean p w y a⟫) =
      pdf p w y * variance p w a y / 2 := by
    simp only [variance, w, ortho_identity p a b hab y _ hs, ← mul_div_assoc, ← sum_div]
  dsimp only at hd
  unfold w at he hd
  simp_rw [he] at hd
  rw [integral_div] at hd
  rw [integrable_output, integral_output]
  refine ⟨?_, hd.2⟩
  simpa only [div_mul_cancel₀ _ (show (2 : ℝ) ≠ 0 by norm_num)] using hd.1.mul_const 2



open TwoObservations Real

/-- Two finite positive prior supports, conditional on one pair of labels. -/
structure Pair (n : ℕ) where
  m : ℕ
  k : ℕ
  a : Law (Fin (m + 1))
  b : Law (Fin (k + 1))
  ha : ∀ i, 0 < a.prob i
  hb : ∀ i, 0 < b.prob i
  A : Fin (m + 1) → Fin n → ℝ
  B : Fin (k + 1) → Fin n → ℝ

namespace Pair

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n ⊕ Fin n)

variable {n : ℕ} (d : Pair n)

abbrev Alphabet := Fin (d.m + 1) × Fin (d.k + 1)

def plus (i : d.Alphabet) : Space n :=
  WithLp.toLp 2 (Sum.elim (fun j => (d.A i.1 j + d.B i.2 j) / √2) (fun _ => 0))

def minus (i : d.Alphabet) : Space n :=
  WithLp.toLp 2 (Sum.elim (fun _ => 0) (fun j => (d.A i.1 j - d.B i.2 j) / √2))

def centers (s : ℝ × ℝ) := √s.1 • d.plus + √s.2 • d.minus

/-- Information in the two rotated observations, in ordinary nats. -/
def joint (s : ℝ × ℝ) :=
  entropy (mix d.a d.b) (d.centers s) - entropy (mix d.a d.b) (0 : d.Alphabet → Space n)

private theorem ortho (i j : d.Alphabet) : ⟪d.minus i, d.plus j⟫ = 0 := by
  simp [PiLp.inner_apply, Fintype.sum_sum_type, plus, minus]

/-- Rotate the observed vector back to the original pair of coordinates. -/
def fiber (r : ℝ) (y : Space n) : Fiber n where
  m := d.m
  k := d.k
  a := d.a.prob
  b := d.b.prob
  ha := d.ha
  hb := d.hb
  A := d.A
  B := d.B
  u i := c r * y (.inl i) + TwoObservations.d r * y (.inr i)
  v i := TwoObservations.d r * y (.inl i) - c r * y (.inr i)

private theorem likelihood {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (y : Space n)
    (i : d.Alphabet) :
    -(2 * (1 : ℝ))⁻¹ * ‖y - d.centers (1 + r, 1 - r) i‖ ^ 2 =
      rotatedLogLike (d.fiber r y).u (d.fiber r y).v r (d.A i.1) (d.B i.2) := by
  have hc := (rotation hr).1
  have he (u v : ℝ) : c r * (c r * u + TwoObservations.d r * v) +
      TwoObservations.d r * (TwoObservations.d r * u - c r * v) = u := by
    linear_combination u * hc
  have hf (u v : ℝ) : TwoObservations.d r * (c r * u + TwoObservations.d r * v) -
      c r * (TwoObservations.d r * u - c r * v) = v := by
    linear_combination v * hc
  rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type, ← sum_add_distrib, mul_sum]
  unfold rotatedLogLike
  refine sum_congr rfl fun j _ => ?_
  simp [centers, plus, minus, fiber, he, hf]
  ring

private theorem posterior_eq {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (y : Space n)
    (i : d.Alphabet) :
    post (mix d.a d.b) (d.centers (1 + r, 1 - r)) y i =
      (d.fiber r y).post r i.1 i.2 := by
  let p := mix d.a d.b
  let C := ∑ j, weight p (Space n) j
  let w (j : d.Alphabet) := d.a.prob j.1 * d.b.prob j.2 *
    exp (rotatedLogLike (d.fiber r y).u (d.fiber r y).v r (d.A j.1) (d.B j.2))
  have hC : 0 < C := by
    simpa [C, Entropy.pdf, Score.density, Score.component] using
      pdf_pos p (fun _ => (0 : Space n)) 0
  have h (j : d.Alphabet) :
      atom p (d.centers (1 + r, 1 - r)) j y = w j * C := by
    have hu : weight p (Space n) j = p.prob j * C := by
      unfold C weight
      rw [← sum_div, p.total, mul_one_div]
    rw [atom, Score.component, hu, d.likelihood hr]
    change (d.a.prob j.1 * d.b.prob j.2 * C) * _ = _
    unfold w
    ring
  change atom p (d.centers (1 + r, 1 - r)) i y /
      (∑ j, atom p (d.centers (1 + r, 1 - r)) j y) = w i / ∑ j, ∑ k, w (j,k)
  simp_rw [h, ← sum_mul, Fintype.sum_prod_type, mul_div_mul_right _ _ hC.ne']

private theorem coordinate_mean (z a : d.Alphabet → Space n) (y : Space n) (j : Fin n ⊕ Fin n) :
    mean (mix d.a d.b) z y a j = ∑ i, post (mix d.a d.b) z y i * a i j := by
  change EuclideanSpace.proj j (∑ i, post (mix d.a d.b) z y i • a i) = _
  rw [map_sum]
  exact sum_congr rfl fun i _ => rfl

private theorem variance_plus {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (y : Space n) :
    variance (mix d.a d.b) (d.centers (1 + r, 1 - r)) d.plus y =
      (d.fiber r y).plus r := by
  unfold variance
  simp only [EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type,
    PiLp.sub_apply, coordinate_mean, posterior_eq _ hr, plus, WithLp.ofLp_toLp,
    Sum.elim_inl, Sum.elim_inr, mul_zero, sum_const_zero, sub_zero, zero_pow (by decide : 2 ≠ 0),
    add_zero, mul_sum]
  rw [sum_comm]
  simp only [Fintype.sum_prod_type]
  rfl

private theorem variance_minus {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (y : Space n) :
    variance (mix d.a d.b) (d.centers (1 + r, 1 - r)) d.minus y =
      (d.fiber r y).minus r := by
  unfold variance
  simp only [EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type,
    PiLp.sub_apply, coordinate_mean, posterior_eq _ hr, minus, WithLp.ofLp_toLp,
    Sum.elim_inl, Sum.elim_inr, mul_zero, sum_const_zero, sub_zero, zero_pow (by decide : 2 ≠ 0),
    zero_add, mul_sum]
  rw [sum_comm]
  simp only [Fintype.sum_prod_type]
  rfl


def experiment (r : ℝ) : Experiment n where
  Ω := Space n
  law := output (mix d.a d.b) (d.centers (1 + r, 1 - r))
  prob := output_probability _ _
  fiber := d.fiber r

theorem partials {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    Partials d.joint r (d.experiment r) := by
  have hc : r ∈ Set.Icc (0 : ℝ) 1 := ⟨hr.1.le, hr.2.le⟩
  have h₁ := orthogonal_derivative (mix d.a d.b) d.plus (√(1 - r) • d.minus)
    (fun i j => by rw [Pi.smul_apply, real_inner_smul_left, ortho, mul_zero])
    (show 0 < 1 + r by linarith [hr.1])
  have h₂ := orthogonal_derivative (mix d.a d.b) d.minus (√(1 + r) • d.plus)
    (fun i j => by rw [Pi.smul_apply, real_inner_smul_left, real_inner_comm, ortho, mul_zero])
    (sub_pos.mpr hr.2)
  dsimp only at h₁ h₂
  have ep : variance (mix d.a d.b) (√(1 + r) • d.plus + √(1 - r) • d.minus) d.plus =
      fun y => (d.fiber r y).plus r := funext (d.variance_plus hc)
  have em : variance (mix d.a d.b) (√(1 + r) • d.plus + √(1 - r) • d.minus) d.minus =
      fun y => (d.fiber r y).minus r := funext (d.variance_minus hc)
  rw [ep] at h₁
  simp_rw [add_comm _ (√(1 + r) • d.plus), em] at h₂
  let c₀ := entropy (mix d.a d.b) (0 : d.Alphabet → Space n)
  exact ⟨h₁.1, h₂.1, h₁.2.sub_const c₀, h₂.2.sub_const c₀⟩

/-- Both partial derivatives and continuity at the zero-precision endpoint
for the actual Gaussian experiment, including repeated codewords. -/
theorem joint_immse : JointIMmse n d.joint := by
  have he := differentiable_entropy (E := Space n) (mix d.a d.b)
  constructor
  · have hc : Continuous d.centers := by unfold centers; fun_prop
    have hj : Continuous d.joint := (he.continuous.comp hc).sub continuous_const
    exact (hj.comp (show Continuous (fun r : ℝ => (1 + r, 1 - r)) by fun_prop)).continuousOn
  · intro r hr
    have hp : DifferentiableAt ℝ (fun s : ℝ × ℝ => √s.1) (1 + r, 1 - r) :=
      differentiableAt_fst.sqrt (by dsimp; linarith [hr.1])
    have hm : DifferentiableAt ℝ (fun s : ℝ × ℝ => √s.2) (1 + r, 1 - r) :=
      differentiableAt_snd.sqrt (by dsimp; linarith [hr.2])
    have hc : DifferentiableAt ℝ d.centers (1 + r, 1 - r) :=
      (hp.smul (differentiableAt_const d.plus)).add (hm.smul (differentiableAt_const d.minus))
    exact (he.differentiableAt.comp _ hc).sub_const _
  · exact fun r hr => ⟨d.experiment r, d.partials hr⟩

/-- Reducing the correlation of the two unit columns can only increase
the information in the appended Gaussian channel. -/
theorem antitone : AntitoneOn (path d.joint) (Set.Icc 0 1) :=
  path_antitone d.joint_immse

end Pair



section Observation

variable [MeasurableSpace ι] [MeasurableSingletonClass ι]

/-- Joint law of the noisy observation and the index of the transmitted word. -/
def observation : Measure (E × ι) :=
  Empirical.output (volume.prod Measure.count) (fun w => atom p z w.2 w.1)

omit [FiniteDimensional ℝ E] in
private theorem atom_meas : Measurable (fun w : E × ι => atom p z w.2 w.1) :=
  measurable_from_prod_countable_left fun i =>
    (show Continuous (atom p z i) by unfold atom Score.component; fun_prop).measurable

private theorem product_integral (f : E × ι → ℝ) (hf : Measurable f) (hn : ∀ w, 0 ≤ f w)
    (hi : Integrable (fun y => ∑ i, f (y, i))) :
    Integrable f (volume.prod Measure.count) ∧
      (∫ w, f w ∂volume.prod Measure.count) = ∫ y, ∑ i, f (y, i) := by
  have hh : Integrable f (volume.prod Measure.count) := by
    refine (integrable_prod_iff hf.aestronglyMeasurable).mpr
      ⟨ae_of_all _ fun _ => Integrable.of_finite, ?_⟩
    simp only [integral_count, Real.norm_of_nonneg (hn _)]
    exact hi
  refine ⟨hh, ?_⟩
  rw [integral_prod f hh]
  simp only [integral_count]

theorem observation_probability : IsProbabilityMeasure (observation p z) := by
  unfold observation
  refine Empirical.output_probability (fun w : E × ι => atom_nonneg p z w.2 w.1) ?_
  exact (product_integral _ (atom_meas p z) (fun w => atom_nonneg p z w.2 w.1)
    (integrable_pdf p z)).2.trans (integral_pdf p z)

theorem observation_integral (f : E × ι → ℝ) (hf : Measurable f) (hn : ∀ w, 0 ≤ f w)
    (hi : Integrable (fun y => ∑ i, atom p z i y * f (y,i))) :
    Integrable f (observation p z) ∧
      (∫ w, f w ∂observation p z) = ∫ y, ∑ i, atom p z i y * f (y,i) := by
  rw [observation, Empirical.output, integrable_withDensity_iff_integrable_smul'
    (atom_meas p z).ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
    integral_withDensity_eq_integral_toReal_smul (atom_meas p z).ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (atom_nonneg p z _ _), smul_eq_mul]
  exact product_integral _ ((atom_meas p z).mul hf)
    (fun w => mul_nonneg (atom_nonneg p z _ _) (hn w)) hi

private def totalEnergy (y : E) := ∑ i, atom p z i y * ‖y - z i‖ ^ 2

omit [MeasurableSpace ι] [MeasurableSingletonClass ι] in
private theorem totalEnergy_int : Integrable (totalEnergy p z) :=
  integrable_finsetSum _ fun i _ => integrable_atom_second p z i

omit [MeasurableSpace ι] [MeasurableSingletonClass ι] in
private theorem totalEnergy_integral :
    (∫ y, totalEnergy p z y) = (Module.finrank ℝ E : ℝ) := by
  unfold totalEnergy
  rw [integral_finsetSum _ (fun i _ => integrable_atom_second p z i)]
  simp_rw [integral_atom_second, ← sum_mul, p.total, one_mul]

theorem noise_energy :
    Integrable (fun w => ‖w.1 - z w.2‖ ^ 2) (observation p z) ∧
      (∫ w, ‖w.1 - z w.2‖ ^ 2 ∂observation p z) = (Module.finrank ℝ E : ℝ) := by
  have h := observation_integral p z (fun w => ‖w.1 - z w.2‖ ^ 2)
    (measurable_from_prod_countable_left fun i => by dsimp; fun_prop)
    (fun _ => sq_nonneg _) (totalEnergy_int p z)
  exact ⟨h.1, h.2.trans (totalEnergy_integral p z)⟩

theorem predicted_energy :
    Integrable (fun w => ‖score p z w.1‖ ^ 2) (observation p z) ∧
      (∫ w, ‖score p z w.1‖ ^ 2 ∂observation p z) = fisher p z := by
  have he (y : E) : (∑ i, atom p z i y * ‖score p z y‖ ^ 2) =
      pdf p z y * ‖score p z y‖ ^ 2 := by rw [← sum_mul]; rfl
  have hi := integrable_fisher p z
  simp_rw [← he] at hi
  have h := observation_integral p z (fun w => ‖score p z w.1‖ ^ 2)
    (((measurable_score p z).comp measurable_fst).norm.pow_const 2) (fun _ => sq_nonneg _) hi
  simp_rw [he] at h
  exact h

theorem error_energy :
    Integrable (fun w => ‖w.1 - z w.2 - score p z w.1‖ ^ 2) (observation p z) ∧
      (∫ w, ‖w.1 - z w.2 - score p z w.1‖ ^ 2 ∂observation p z) =
        (Module.finrank ℝ E : ℝ) - fisher p z := by
  have he (y : E) : (∑ i, atom p z i y * ‖y - z i - score p z y‖ ^ 2) =
      totalEnergy p z y - pdf p z y * ‖score p z y‖ ^ 2 := by
    unfold totalEnergy
    rw [← posterior_variance, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [← mul_assoc, pdf_post, score_eq,
      show y - z i - (y - mean p z y z) = mean p z y z - z i by abel, norm_sub_rev]
  have hi : Integrable (fun y => totalEnergy p z y - pdf p z y * ‖score p z y‖ ^ 2) :=
    (totalEnergy_int p z).sub (integrable_fisher p z)
  simp_rw [← he] at hi
  have hm : Measurable (fun w : E × ι => ‖w.1 - z w.2 - score p z w.1‖ ^ 2) :=
    measurable_from_prod_countable_left fun i =>
      ((measurable_id.sub (measurable_const (a := z i))).sub (measurable_score p z)).norm.pow_const 2
  have h := observation_integral p z _ hm (fun _ => sq_nonneg _) hi
  simp_rw [he] at h
  rw [integral_sub (totalEnergy_int p z) (integrable_fisher p z), totalEnergy_integral] at h
  exact h

end Observation



section Marginal

variable {n : ℕ}

private theorem moments_of_integrals (e : Estimate n) {v k : ℝ}
    (hi : Integrable e.energy e.law) (hp : Integrable e.predicted e.law)
    (he : Integrable e.error e.law)
    (hi' : (∫ w, e.energy w ∂e.law) = n * v)
    (hp' : (∫ w, e.predicted w ∂e.law) = n * v ^ 2 * k)
    (he' : (∫ w, e.error w ∂e.law) = n * v * (1 - v * k)) :
    e.Moments v k := by
  have ha : e.cross = fun w => (e.energy w - e.predicted w - e.error w) / 2 := by
    funext w
    simp only [Estimate.cross, Estimate.energy, Estimate.predicted, Estimate.error,
      ← sum_sub_distrib, sum_div]
    refine sum_congr rfl fun i _ => ?_
    ring
  refine ⟨hi', ?_, hp', he, hp, ?_⟩
  · have hs : Integrable (fun w => e.energy w - e.predicted w) e.law := hi.sub hp
    rw [ha, integral_div, integral_sub hs he, integral_sub hi hp, hi', hp', he']
    ring
  · rw [ha]
    exact ((hi.sub hp).sub he).div_const _

variable {X : Type} [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    (q : Law X) (u : X → EuclideanSpace ℝ (Fin n))

/-- The probability space records the standardized observation and the
transmitted index. The estimate itself only uses the observation. -/
def estimate (v : ℝ) : Estimate n where
  Ω := EuclideanSpace ℝ (Fin n) × X
  law := observation q u
  prob := observation_probability q u
  noise w := ⇑(√v • (w.1 - u w.2))
  estimate w := ⇑(√v • score q u w.1)

private theorem scale_sq (x : EuclideanSpace ℝ (Fin n)) {v : ℝ} (hv : 0 < v) :
    (∑ i, (√v • x) i ^ 2) = v * ‖x‖ ^ 2 := by
  rw [← EuclideanSpace.real_norm_sq_eq, norm_smul, mul_pow, Real.norm_of_nonneg (sqrt_nonneg _),
    Real.sq_sqrt hv.le]

theorem estimate_moments (hn : 0 < (n : ℝ)) {v : ℝ} (hv : 0 < v) :
    (estimate q u v).Moments v (fisher q u / (n * v)) := by
  have hei : (estimate q u v).energy = fun w => v * ‖w.1 - u w.2‖ ^ 2 :=
    funext fun w => scale_sq _ hv
  have hep : (estimate q u v).predicted = fun w => v * ‖score q u w.1‖ ^ 2 :=
    funext fun w => scale_sq _ hv
  have hee : (estimate q u v).error = fun w => v * ‖w.1 - u w.2 - score q u w.1‖ ^ 2 := by
    funext w
    rw [← scale_sq _ hv, smul_sub]
    rfl
  obtain ⟨hi, hi'⟩ := noise_energy q u
  obtain ⟨hp, hp'⟩ := predicted_energy q u
  obtain ⟨he, he'⟩ := error_energy q u
  simp only [finrank_euclideanSpace_fin] at hi' he'
  have hl : (estimate q u v).law = observation q u := rfl
  apply moments_of_integrals
  · rw [hei, hl]
    exact hi.const_mul _
  · rw [hep, hl]
    exact hp.const_mul _
  · rw [hee, hl]
    exact he.const_mul _
  · rw [hei]
    change (∫ w, v * ‖w.1 - u w.2‖ ^ 2 ∂observation q u) = _
    rw [integral_const_mul, hi', mul_comm]
  · rw [hep]
    change (∫ w, v * ‖score q u w.1‖ ^ 2 ∂observation q u) = _
    rw [integral_const_mul, hp']
    field_simp
  · rw [hee]
    change (∫ w, v * ‖w.1 - u w.2 - score q u w.1‖ ^ 2 ∂observation q u) = _
    rw [integral_const_mul, he']
    field_simp

/-- A complete marginal I-MMSE profile at a fixed label. The Fisher trace
is divided by the dimension and expressed at noise variance `v`. -/
def profile (hn : 0 < (n : ℝ)) : Profile n where
  info := information q u
  K v := fisher q (√(v⁻¹) • u) / (n * v)
  immse v hv := by
    let w := √(v⁻¹) • u
    have hm := estimate_moments q w hn hv
    refine ⟨estimate q w v, hm, ?_⟩
    rw [Estimate.error_identity _ hm]
    have hd := information_derivative q u (inv_pos.mpr hv)
    rw [finrank_euclideanSpace_fin] at hd
    convert! hd using 1
    unfold w
    field_simp

end Marginal



namespace Labels

variable {L : Type} [Fintype L] (q : Law L) {Ω : L → Type} [m : ∀ i, MeasurableSpace (Ω i)]
    (μ : ∀ i, Measure (Ω i))

omit [Fintype L] in
private theorem inclusion (i : L) : MeasurableEmbedding (Sigma.mk i : Ω i → Sigma Ω) := by
  refine ⟨sigma_mk_injective, measurable_iff_le_map.mpr (iInf_le _ i), ?_⟩
  intro s hs
  apply MeasurableSpace.measurableSet_iInf.mpr
  intro j
  change MeasurableSet ((Sigma.mk j : Ω j → Sigma Ω) ⁻¹' (Sigma.mk i '' s))
  by_cases h : i = j
  · subst j
    rwa [Set.preimage_image_eq _ sigma_mk_injective]
  · have he : (Sigma.mk j : Ω j → Sigma Ω) ⁻¹' (Sigma.mk i '' s) = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      rintro x ⟨y, _, hy⟩
      exact h (congrArg Sigma.fst hy)
    rw [he]
    exact MeasurableSet.empty

/-- Sample a finite label, then an observation from its conditional law. -/
def law : Measure (Sigma Ω) :=
  Measure.sum fun i => ENNReal.ofReal (q.prob i) • (μ i).map (Sigma.mk i)

theorem probability (h : ∀ i, IsProbabilityMeasure (μ i)) :
    IsProbabilityMeasure (law q μ) := by
  constructor
  rw [law, Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
  have hi (i : L) : (μ i).map (Sigma.mk i) Set.univ = 1 := by
    rw [Measure.map_apply (inclusion i).measurable MeasurableSet.univ, Set.preimage_univ]
    exact (h i).measure_univ
  simp only [smul_apply, smul_eq_mul, hi, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => q.nonneg i), q.total, ENNReal.ofReal_one]

theorem integrate (f : Sigma Ω → ℝ)
    (hi : ∀ i, Integrable (fun w => f ⟨i,w⟩) (μ i)) :
    Integrable f (law q μ) ∧ (∫ w, f w ∂law q μ) =
      ∑ i, q.prob i * ∫ w, f ⟨i,w⟩ ∂μ i := by
  have hh (i : L) : Integrable f (ENNReal.ofReal (q.prob i) • (μ i).map (Sigma.mk i)) :=
    ((inclusion i).integrable_map_iff.mpr (hi i)).smul_measure ENNReal.ofReal_ne_top
  rw [law, Measure.sum_fintype]
  refine ⟨integrable_finsetSum_measure.mpr (fun i _ => hh i), ?_⟩
  rw [integral_finsetSum_measure (fun i _ => hh i)]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_smul_measure, ENNReal.toReal_ofReal (q.nonneg i), smul_eq_mul,
    (inclusion i).integral_map]

variable {n : ℕ}

def experiment (e : L → Experiment n) : Experiment n where
  Ω := Σ i, (e i).Ω
  law := law q (fun i => (e i).law)
  prob := probability q _ (fun i => (e i).prob)
  fiber w := (e w.1).fiber w.2

private theorem average_deriv {f : L → ℝ → ℝ} {a : L → ℝ} {s : ℝ}
    (hd : ∀ i, HasDerivAt (f i) (a i / 2) s) :
    HasDerivAt (fun t => ∑ i, q.prob i * f i t) ((∑ i, q.prob i * a i) / 2) s := by
  simp only [sum_div, mul_div_assoc]
  exact HasDerivAt.fun_sum fun i _ => (hd i).const_mul _

/-- The rotated information comparison applies to finite mixtures of
conditional laws when the selected label is disclosed. -/
theorem joint_immse {J : L → ℝ × ℝ → ℝ} (h : ∀ i, JointIMmse n (J i)) :
    JointIMmse n (fun s => ∑ i, q.prob i * J i s) := by
  constructor
  · exact continuousOn_finsetSum _ fun i _ => continuousOn_const.mul (h i).continuous
  · exact fun r hr => DifferentiableAt.fun_sum fun i _ =>
      ((h i).smooth r hr).const_mul _
  intro r hr
  choose e he using fun i => (h i).partials r hr
  let μ := fun i => (e i).law
  obtain ⟨hp, hp'⟩ := integrate q μ (fun w => ((e w.1).fiber w.2).plus r)
    (fun i => (he i).plus_int)
  obtain ⟨hm, hm'⟩ := integrate q μ (fun w => ((e w.1).fiber w.2).minus r)
    (fun i => (he i).minus_int)
  refine ⟨experiment q e, hp, hm, ?_, ?_⟩
  · have hd := average_deriv q (fun i => (he i).plus)
    rw [← hp'] at hd
    exact hd
  · have hd := average_deriv q (fun i => (he i).minus)
    rw [← hm'] at hd
    exact hd



def estimate (e : L → Estimate n) : Estimate n where
  Ω := Σ i, (e i).Ω
  law := law q (fun i => (e i).law)
  prob := probability q _ (fun i => (e i).prob)
  noise w := (e w.1).noise w.2
  estimate w := (e w.1).estimate w.2

private theorem energy_int {e : Estimate n} {v k : ℝ} (h : e.Moments v k) :
    Integrable e.energy e.law := by
  have he : e.energy = fun w => e.error w + e.predicted w + 2 * e.cross w := by
    funext w
    simp only [Estimate.error, Estimate.predicted, Estimate.energy, Estimate.cross,
      mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    ring
  rw [he]
  exact (h.error_int.add h.predicted_int).add (h.cross_int.const_mul 2)

private theorem moments {e : L → Estimate n} {v : ℝ} {k : L → ℝ}
    (h : ∀ i, (e i).Moments v (k i)) :
    (estimate q e).Moments v (∑ i, q.prob i * k i) := by
  let μ := fun i => (e i).law
  obtain ⟨_, hi⟩ := integrate q μ (fun w => (e w.1).energy w.2) (fun i => energy_int (h i))
  obtain ⟨hc, hc'⟩ := integrate q μ (fun w => (e w.1).cross w.2) (fun i => (h i).cross_int)
  obtain ⟨hp, hp'⟩ := integrate q μ (fun w => (e w.1).predicted w.2)
    (fun i => (h i).predicted_int)
  have he := (integrate q μ (fun w => (e w.1).error w.2) (fun i => (h i).error_int)).1
  refine ⟨hi.trans ?_, hc'.trans ?_, hp'.trans ?_, he, hp, hc⟩
  · simp only [μ, fun i => (h i).noise_energy, ← sum_mul, q.total, one_mul]
  · simp only [μ, fun i => (h i).orthogonal, mul_zero, sum_const_zero]
  · simp only [μ, fun i => (h i).fisher, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    ring

/-- Average the information and the Fisher trace over a finite label,
with the label retained in the observation space at each variance. -/
def profile (p : L → Profile n) : Profile n where
  info t := ∑ i, q.prob i * (p i).info t
  K v := ∑ i, q.prob i * (p i).K v
  immse v hv := by
    choose e he hd using fun i => (p i).immse v hv
    refine ⟨estimate q e, moments q he, ?_⟩
    have hh := average_deriv q hd
    have hi := (integrate q (fun i => (e i).law) (fun w => (e w.1).error w.2)
      (fun i => (he i).error_int)).2
    rw [← hi] at hh
    exact hh

end Labels


section Reduction

private theorem enumerate (q : Law ι) :
    ∃ (m : ℕ) (f : Fin (m + 1) → ι), (∀ i, 0 < q.prob (f i)) ∧
      ∀ a : ι → ℝ, (∀ i, q.prob i = 0 → a i = 0) → (∑ i, a (f i)) = ∑ i, a i := by
  classical
  let S := {i : ι // 0 < q.prob i}
  have hh : Nonempty S := by
    by_contra hn
    have hu (i : ι) : q.prob i ≤ 0 := le_of_not_gt fun hi => hn ⟨⟨i,hi⟩⟩
    have hz := sum_nonpos (s := univ) (fun i _ => hu i)
    rw [q.total] at hz
    exact one_pos.not_ge hz
  let m := Fintype.card S - 1
  have hc : Fintype.card S = m + 1 := (Nat.sub_add_cancel (Fintype.card_pos (α := S))).symm
  let e : Fin (m + 1) ≃ S := (Fintype.equivFinOfCardEq hc).symm
  refine ⟨m, fun i => (e i).val, fun i => (e i).property, fun a ha => ?_⟩
  refine (e.sum_comp (fun i => a i.val)).trans ?_
  have h := Fintype.sum_subtype_add_sum_subtype (fun i => 0 < q.prob i) a
  have hz : (∑ i : {i // ¬0 < q.prob i}, a i.val) = 0 :=
    sum_eq_zero fun i _ => ha _ (le_antisymm (le_of_not_gt i.property) (q.nonneg _))
  rw [hz, add_zero] at h
  exact h

variable {κ : Type*} [Fintype κ] {n : ℕ}

/-- The two Gaussian blocks, on arbitrary finite alphabets. Neither input
law has to have full support. -/
def blocks (A : ι → Fin n → ℝ) (B : κ → Fin n → ℝ) (s : ℝ × ℝ) (i : ι × κ) :
    Pair.Space n :=
  √s.1 • (WithLp.toLp 2 (Sum.elim (fun j => (A i.1 j + B i.2 j) / √2) (fun _ => 0)) :
    Pair.Space n) +
  √s.2 • (WithLp.toLp 2 (Sum.elim (fun _ => 0) (fun j => (A i.1 j - B i.2 j) / √2)) :
    Pair.Space n)

def joint (p : Law ι) (q : Law κ) (A : ι → Fin n → ℝ) (B : κ → Fin n → ℝ) (s : ℝ × ℝ) :=
  entropy (mix p q) (blocks A B s) - entropy (mix p q) (0 : ι × κ → Pair.Space n)

/-- Removing zero-probability input letters preserves the two-block
information at every pair of precisions. -/
theorem joint_immse (q : Law κ) (A : ι → Fin n → ℝ) (B : κ → Fin n → ℝ) :
    JointIMmse n (joint p q A B) := by
  obtain ⟨m,f,hf,hs⟩ := enumerate p
  obtain ⟨k,g,hg,ht⟩ := enumerate q
  let a : Law (Fin (m + 1)) :=
    ⟨p.prob ∘ f, fun i => (hf i).le, (hs p.prob (fun _ h => h)).trans p.total⟩
  let b : Law (Fin (k + 1)) :=
    ⟨q.prob ∘ g, fun i => (hg i).le, (ht q.prob (fun _ h => h)).trans q.total⟩
  let d : Pair n := ⟨m,k,a,b,hf,hg,A ∘ f,B ∘ g⟩
  have he (w : ι × κ → Pair.Space n) :
      entropy (mix a b) (fun ij => w (f ij.1, g ij.2)) = entropy (mix p q) w := by
    have hd : pdf (mix a b) (fun ij => w (f ij.1, g ij.2)) = pdf (mix p q) w := by
      funext y
      let F (i : ι) (j : κ) := atom (mix p q) w (i,j) y
      change (∑ ij : Fin (m + 1) × Fin (k + 1), F (f ij.1) (g ij.2)) =
        ∑ ij : ι × κ, F ij.1 ij.2
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      have h₂ (i : ι) : (∑ j, F i (g j)) = ∑ j, F i j := by
        refine ht _ fun j hj => ?_
        simp [F, atom, Score.component, weight, mix, hj]
      simp_rw [h₂]
      refine hs (fun i => ∑ j, F i j) fun i hi => ?_
      simp [F, atom, Score.component, weight, mix, hi]
    simp only [entropy, Entropy.loss, hd]
  have hj : d.joint = joint p q A B := by
    funext s
    exact congrArg₂ (· - ·) (he (blocks A B s)) (he 0)
  rw [← hj]
  exact d.joint_immse

end Reduction

end Letters.InformationDerivative
