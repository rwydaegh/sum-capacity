import Six.PosteriorLaw
import Six.Bayes
import Six.CoarseCost

/-! Resampling a description from the Gaussian observation preserves its
output information. The change in reconstruction cost is the correlation
of the resampled reconstruction with the noise. -/

noncomputable section
namespace Six.Label
open Letters Letters.Entropy MeasureTheory ProbabilityTheory Real Finset
open scoped RealInnerProductSpace

variable {ι α : Type} [Fintype ι] [Fintype α] {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

namespace Resample
variable {p : Law ι} (s : Split p α) (x : ι → E)

local notation "γ" => stdGaussian E

private def term (a : α) (y : E) :=
  s.weight.prob a * (pdf (s.post a) x y * loss (s.post a) x y) +
    negMulLog (s.weight.prob a) * pdf (s.post a) x y

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem log_kernel (y : E) :
    pdf p x y * (∑ a, (kernel s x y).prob a * log ((kernel s x y).prob a)) =
      pdf p x y * loss p x y - ∑ a, term s x a y := by
  conv_rhs => rw [← mix_pdf s x y, sum_mul, ← sum_sub_distrib]
  rw [mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [← mul_assoc, joint]
  by_cases hw : s.weight.prob a = 0
  · simp [term, hw]
  · have hj : (kernel s x y).prob a = s.weight.prob a * pdf (s.post a) x y / pdf p x y := rfl
    rw [hj, log_div (mul_ne_zero hw (pdf_pos _ _ _).ne') (pdf_pos _ _ _).ne',
      log_mul hw (pdf_pos _ _ _).ne']
    unfold term loss negMulLog
    ring

private theorem term_int (a : α) : Integrable (term s x a) :=
  ((integrable_pdf_loss (s.post a) x x).const_mul _).add ((integrable_pdf (s.post a) x).const_mul _)

private theorem term_mean (a : α) :
    (∫ y, term s x a y) = s.weight.prob a * gaussian x (s.post a).prob +
      negMulLog (s.weight.prob a) := by
  unfold term
  rw [integral_add ((integrable_pdf_loss (s.post a) x x).const_mul _)
    ((integrable_pdf (s.post a) x).const_mul _), integral_const_mul, integral_const_mul,
    integral_pdf, mul_one, gaussian_eq]
  rfl

theorem output_log :
    (∑ i, p.prob i * ∑ a, logAvg (noise s x i) a) =
      s.outputInfo x / 2 - disc s.weight.prob := by
  have ht := test p x (fun y => ∑ a, (kernel s x y).prob a * log ((kernel s x y).prob a))
    (fun i => integrable_finsetSum _ (fun a _ => log_int _ (noise_cont s x i) a))
  have hi (i : ι) :
      (∫ g, ∑ a, (kernel s x (x i + g)).prob a * log ((kernel s x (x i + g)).prob a) ∂γ) =
      ∑ a, logAvg (noise s x i) a :=
    integral_finsetSum _ (fun a _ => log_int _ (noise_cont s x i) a)
  simp_rw [hi, log_kernel s x] at ht
  rw [ht, integral_sub (integrable_pdf_loss p x x)
    (integrable_finsetSum _ (fun a _ => term_int s x a)),
    integral_finsetSum _ (fun a _ => term_int s x a)]
  simp_rw [term_mean, sum_add_distrib, Split.outputInfo, gaussian_eq x p]
  unfold disc Entropy.entropy
  ring

private theorem affine_int (u v : E) : Integrable (fun g => ⟪v, u+g⟫) γ := by
  simp_rw [inner_add_right]
  exact (integrable_const _).add (inner_int v)

private theorem affine_mean (u v : E) : (∫ g, ⟪v,u+g⟫ ∂γ) = ⟪v,u⟫ := by
  simp_rw [inner_add_right]
  rw [integral_add (integrable_const _) (inner_int v), inner_mean]
  simp

private theorem affine_corr (a : α) (v : E) (i : ι) :
    (∫ g, (noise s x i g).prob a * ⟪v,x i+g⟫ ∂γ) =
      (newRow s x i).prob a * ⟪v,x i⟫ + corr (noise s x i) a v := by
  simp_rw [inner_add_right, mul_add]
  rw [integral_add ((prob_int _ (noise_cont s x i) a).mul_const _)
    (prod_int _ (noise_cont s x i) a (inner_int v)), integral_mul_const]
  rfl

theorem first_moment (a : α) (v : E) :
    (∑ i, p.prob i * (newRow s x i).prob a * ⟪v,x i⟫) +
      (∑ i, p.prob i * corr (noise s x i) a v) =
      ∑ i, s.weight.prob a * (s.post a).prob i * ⟪v,x i⟫ := by
  have ht := readout s x a (fun y => ⟪v,y⟫) (fun i => affine_int (x i) v)
  simp only [affine_mean, affine_corr, mul_add, sum_add_distrib, mul_sum, ← mul_assoc] at ht
  exact ht

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem expand_risk (p : Law ι) (m : α → E) (k : ι → Law α) :
    risk p x m k = (∑ i, p.prob i * ‖x i‖^2) +
      (∑ a, (avg p k).prob a * ‖m a‖^2) -
      2 * ∑ a, ∑ i, p.prob i * (k i).prob a * ⟪m a, x i⟫ := by
  have he (i : ι) :
      p.prob i * (∑ a, (k i).prob a * ‖x i - m a‖ ^ 2) =
        p.prob i * ‖x i‖^2 +
        (∑ a, p.prob i * (k i).prob a * ‖m a‖^2) -
        2 * ∑ a, p.prob i * (k i).prob a * ⟪m a,x i⟫ := by
    have hx : p.prob i * ‖x i‖^2 = ∑ a, p.prob i * (k i).prob a * ‖x i‖^2 := by
      rw [← sum_mul, ← mul_sum, Law.total, mul_one]
    rw [hx, mul_sum, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun a _ => ?_
    rw [norm_sub_rev, norm_sub_sq_real]
    ring
  simp_rw [risk, he, sum_sub_distrib, sum_add_distrib, ← mul_sum]
  rw [sum_comm (f := fun i a => p.prob i * (k i).prob a * ‖m a‖^2),
    sum_comm (f := fun i a => p.prob i * (k i).prob a * ⟪m a,x i⟫)]
  simp only [← sum_mul, avg]

theorem distortion (p : Law ι) (m : α → E) (k : ι → Law α) :
    risk p x m k - risk p x m (newRow (reverse p k) x) =
      -2 * ∑ i, p.prob i * ∑ a, corr (noise (reverse p k) x i) a (m a) := by
  have he := sum_congr (s₁ := univ) rfl (fun a _ => first_moment (reverse p k) x a (m a))
  simp only [reverse_joint, sum_add_distrib] at he
  rw [expand_risk, expand_risk, marginal, reverse_weight]
  rw [sum_comm (f := fun a i => p.prob i * corr (noise (reverse p k) x i) a (m a))] at he
  simp only [← mul_sum] at he
  linarith

end Resample

open Resample in
/-- Draw a new label using only the noisy reading. The charge in each
input row is bounded against every fixed reconstruction point, so one
can later average the bound over any other label given the input. -/
theorem gaussian_posterior (p : Law ι) (x : ι → E) (m : α → E) (k : ι → Law α) :
    ∃ (k' : ι → Law α) (e : ι → ℝ),
      (∑ i, p.prob i * e i) ≤ 4 * ((reverse p k).outputInfo x - mutualInfo p k') +
        3/8 * (risk p x m k - risk p x m k') ∧
      ∀ (i : ι) (r : E), 0 ≤ e i + 9/256 * ∑ a, (k' i).prob a * ‖r - m a‖^2 := by
  let s := reverse p k
  let k' := newRow s x
  let A (i : ι) := ∑ a, logAvg (Resample.noise s x i) a
  let B (i : ι) := ∑ a, corr (Resample.noise s x i) a (m a)
  let e (i : ι) := 8 * (A i + disc (k' i).prob) - 3/4 * B i
  refine ⟨k', e, ?_, fun i r => row_estimate _ (noise_cont s x i) m r⟩
  have he (i : ι) : p.prob i * e i =
      8 * (p.prob i * A i + p.prob i * disc (k' i).prob) - 3/4 * (p.prob i * B i) := by
    unfold e
    ring
  have hA : ∑ i, p.prob i * A i = s.outputInfo x / 2 - disc s.weight.prob := output_log s x
  have hB : risk p x m k - risk p x m k' = -2 * ∑ i, p.prob i * B i :=
    distortion x p m k
  have hk : (avg p k').prob = s.weight.prob := marginal s x
  simp_rw [he, sum_sub_distrib, ← mul_sum, sum_add_distrib, hA, mutualInfo, hk, hB]
  unfold s
  exact le_of_eq (by ring)

end Six.Label
