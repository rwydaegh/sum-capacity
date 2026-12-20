import Six.LabelQuadratic
import Letters.GaussianBlock

/-! Quadratic perturbations of a finite prior through a Gaussian channel.
The posterior average is bounded by the same uniform norm as the perturbation.
This gives a two-sided expansion with no differentiation under the integral. -/

noncomputable section
namespace Six.Label
open Letters Letters.Entropy Letters.InformationDerivative MeasureTheory Filter Finset Real
open scoped Topology

variable {ι : Type} [Fintype ι]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem post_bound (p : Law ι) (x : ι → E) (f : ι → ℝ) (y : E) :
    |∑ i, post p x y i * f i| ≤ ‖f‖ := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i, post p x y i * ‖f‖ := by
      refine sum_le_sum fun i _ => ?_
      rw [abs_mul, abs_of_nonneg (post_nonneg p x y i)]
      exact mul_le_mul_of_nonneg_left (norm_le_pi_norm f i) (post_nonneg p x y i)
    _ = _ := by rw [← sum_mul, post_sum, one_mul]

theorem integrable_post_sq (p : Law ι) (x : ι → E) (f : ι → ℝ) :
    Integrable (fun y => pdf p x y * (∑ i, post p x y i * f i)^2) := by
  have ha (j : ι) : Continuous (atom p x j) := by unfold atom Score.component; fun_prop
  have hp : Continuous (pdf p x) := continuous_finsetSum _ fun j _ => ha j
  have hb (j : ι) : Continuous (fun y => post p x y j) :=
    (ha j).div hp fun y => (pdf_pos _ _ _).ne'
  refine ((integrable_pdf p x).mul_const (‖f‖^2)).mono'
    (hp.mul ((continuous_finsetSum _ fun j _ => (hb j).mul continuous_const).pow 2)).aestronglyMeasurable ?_
  filter_upwards with y
  rw [Real.norm_of_nonneg (mul_nonneg (pdf_pos p x y).le (sq_nonneg _))]
  exact mul_le_mul_of_nonneg_left (sq_le_sq.mpr
    ((post_bound p x f y).trans (le_abs_self _))) (pdf_pos p x y).le

private theorem perturb_term {a b v t ε : ℝ} (ha : 0 ≤ a) (hb : b = a * (1+t*v))
    (hu : |t*v| ≤ ε) (he : ε < 1) :
    t^2 * (a * v^2) ≤ 2*(1+ε)*(b*(log b-log a)-(b-a)) ∧
    2*(1-ε)*(b*(log b-log a)-(b-a)) ≤ t^2 * (a * v^2) := by
  subst b
  rcases ha.eq_or_lt with h | h
  · simp [← h]
  have hp : 0 < 1+t*v := by linarith [(abs_le.mp hu).1]
  have hn := (abs_nonneg _).trans hu
  rw [log_mul h.ne' hp.ne']
  have hh := kl_quadratic hu he
  constructor
  · linarith only [mul_le_mul_of_nonneg_left ((div_le_iff₀ (by positivity : 0 < 2*(1+ε))).mp
      hh.1) h.le]
  · linarith only [mul_le_mul_of_nonneg_left ((le_div_iff₀ (by linarith : 0 < 2*(1-ε))).mp
      hh.2) h.le]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem perturb_pdf {p q : Law ι} (x : ι → E) {f : ι → ℝ} {t : ℝ}
    (hq : ∀ i, q.prob i = p.prob i * (1+t*f i)) (y : E) :
    pdf q x y = pdf p x y * (1+t*(∑ i, post p x y i * f i)) := by
  rw [mul_add, mul_one, mul_left_comm (pdf p x y) t, mul_sum]
  simp_rw [← mul_assoc, pdf_post]
  change (∑ i, atom q x i y) = (∑ i, atom p x i y) + _
  rw [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [GaussianBlock.atom_eq, GaussianBlock.atom_eq, hq]
  ring

private theorem perturb_input {p q : Law ι} {f : ι → ℝ} {t ε : ℝ} (he : ε < 1)
    (hu : ∀ i, |t*f i| ≤ ε) (hq : ∀ i, q.prob i = p.prob i * (1+t*f i)) :
    2*(1-ε)*(∑ i, q.prob i * (log (q.prob i) - log (p.prob i))) ≤
      t^2 * ∑ i, p.prob i * f i ^ 2 := by
  have h := sum_le_sum (s := univ) (fun i _ =>
    (perturb_term (p.nonneg i) (hq i) (hu i) he).2)
  simpa only [← mul_sum, sum_sub_distrib, p.total, q.total, sub_self, sub_zero] using h

private theorem perturb_output {p q : Law ι} (x : ι → E) {f : ι → ℝ} {t ε : ℝ}
    (he : ε < 1) (hu : ∀ y, |t*(∑ i, post p x y i * f i)| ≤ ε)
    (hq : ∀ i, q.prob i = p.prob i * (1+t*f i)) :
    t^2 * (∫ y, pdf p x y * (∑ i, post p x y i * f i)^2) ≤
      2*(1+ε)*(∫ y, pdf q x y * (log (pdf q x y) - log (pdf p x y))) := by
  have hk := integrable_outputKL p q x
  have hd : Integrable (fun y => pdf q x y - pdf p x y) := (integrable_pdf q x).sub (integrable_pdf p x)
  have h := integral_mono ((integrable_post_sq p x f).const_mul (t^2))
    ((hk.sub hd).const_mul (2*(1+ε))) (fun y =>
      (perturb_term (pdf_pos p x y).le (perturb_pdf x hq y) (hu y) he).1)
  simp only [Pi.sub_def] at h
  rw [integral_const_mul, integral_const_mul, integral_sub hk hd,
    integral_sub (integrable_pdf q x) (integrable_pdf p x), integral_pdf, integral_pdf,
    sub_self, sub_zero] at h
  exact h

private theorem perturb_bound {p : Law ι} {ρ : ℝ} {x : ι → E} (h : SDPI x ρ p)
    (hρ : 0 ≤ ρ) (f : ι → ℝ) (hf : ∑ i, p.prob i * f i = 0)
    {ε : ℝ} (he : 0 < ε) (he' : ε < 1) :
    (1-ε) * (∫ y, pdf p x y * (∑ i, post p x y i * f i)^2) ≤
      (1+ε) * (ρ * ∑ i, p.prob i * f i ^ 2) := by
  let t := ε / (1 + ‖f‖)
  have ht : 0 < t := by unfold t; positivity
  have hb (v : ℝ) (hv : |v| ≤ ‖f‖) : |t*v| ≤ ε := by
    rw [abs_mul, abs_of_pos ht]
    exact (mul_le_mul_of_nonneg_left (show |v| ≤ 1 + ‖f‖ by linarith) ht.le).trans_eq
      (div_mul_cancel₀ _ (by positivity : 1 + ‖f‖ ≠ 0))
  have hu (i : ι) := hb (f i) (norm_le_pi_norm f i)
  let q : Law ι :=
    { prob := fun i => p.prob i * (1+t*f i)
      nonneg := fun i => mul_nonneg (p.nonneg i) (by linarith [(abs_le.mp (hu i)).1])
      total := by
        simp_rw [mul_add, mul_one, mul_left_comm (p.prob _) t, sum_add_distrib, ← mul_sum,
          p.total, hf, mul_zero, add_zero] }
  have hq (i : ι) : q.prob i = p.prob i * (1+t*f i) := rfl
  have hk := h q (fun i hi => by rw [hq, hi, zero_mul])
  have hi := perturb_input he' hu hq
  have ho := perturb_output x he' (fun y => hb _ (post_bound p x f y)) hq
  apply (mul_le_mul_iff_right₀ (sq_pos_of_pos ht)).mp
  linarith only [mul_le_mul_of_nonneg_left ho (sub_nonneg.mpr he'.le),
    mul_le_mul_of_nonneg_left hk (show 0 ≤ 2*(1+ε)*(1-ε) by
      exact mul_nonneg (by positivity) (sub_nonneg.mpr he'.le)),
    mul_le_mul_of_nonneg_left hi (show 0 ≤ (1+ε)*ρ by positivity)]

theorem SDPI.correlation {p : Law ι} {ρ : ℝ} {x : ι → E} (h : SDPI x ρ p)
    (hρ : 0 ≤ ρ) (f : ι → ℝ) (hf : ∑ i, p.prob i * f i = 0) :
    (∫ y, pdf p x y * (∑ i, post p x y i * f i)^2) ≤ ρ * ∑ i, p.prob i * f i ^ 2 := by
  have ht : Tendsto (fun ε : ℝ => ε) (𝓝[>] (0:ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hl := (ht.const_sub 1).mul_const (∫ y, pdf p x y * (∑ i, post p x y i * f i)^2)
  have hr := (ht.const_add 1).mul_const (ρ * ∑ i, p.prob i * f i ^ 2)
  rw [sub_zero, one_mul] at hl
  rw [add_zero, one_mul] at hr
  refine le_of_tendsto_of_tendsto hl hr ?_
  filter_upwards [self_mem_nhdsWithin, ht.eventually (gt_mem_nhds zero_lt_one)] with ε he he'
  exact perturb_bound h hρ f hf he he'

/-- A class which cannot gain by splitting has squared maximal correlation at most
`(c-1)/c` with its unit-noise observation. -/
theorem NoGain.correlation {x : ι → E} {c : ℝ} {p : Law ι} (h : NoGain x c p)
    (hc : 1 < c) (f : ι → ℝ) (hf : ∑ i, p.prob i * f i = 0) :
    (∫ y, pdf p x y * (∑ i, post p x y i * f i)^2) ≤ (c-1)/c * ∑ i, p.prob i * f i ^ 2 :=
  (h.sdpi hc).correlation (div_nonneg (sub_nonneg.mpr hc.le) (zero_lt_one.trans hc).le) f hf

end Six.Label
