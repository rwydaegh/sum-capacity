import Six.Posterior
import Six.LabelIntegral
import Letters.FisherTangent

/-! Equating the entropy drop of a finite prior with the information
in the noisy word. The reference observation has unit Gaussian noise.
All entropies in the identities below are in nats. -/

noncomputable section

namespace Six.Label
open Letters Entropy InformationDerivative Real MeasureTheory ProbabilityTheory Finset
open scoped RealInnerProductSpace

variable {ι α : Type} [Fintype ι] [Fintype α] {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local notation "γ" => stdGaussian E

theorem gaussian_zero (p : Law ι) :
    gaussian (fun _ => (0:E)) p.prob = (Module.finrank ℝ E : ℝ) * (1 + log (2*π)) / 2 := by
  rw [gaussian_eq]
  have h := ShiftLaw.doubled_entropy_zero (E := E) p
  rw [log_mul (by positivity) (exp_pos _).ne', log_exp] at h
  change Entropy.entropy p (0 : ι → E) = _
  linarith

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem noise_loss (p : Law ι) (u y : E) :
    loss p (fun _ => u) y = ‖y-u‖^2 / 2 + (Module.finrank ℝ E : ℝ) / 2 * log (2*π) := by
  have he : pdf p (fun _ => u) y = GaussianList.pdf 1 (y-u) := by
    change (∑ i, atom p (fun _ => u) i y) = _
    simp only [GaussianBlock.atom_eq, ← sum_mul, p.total, one_mul]
  rw [loss, he, GaussianList.pdf, Real.log_div (Real.exp_pos _).ne'
    (show GaussianList.mass E 1 ≠ 0 by unfold GaussianList.mass; positivity), Real.log_exp,
    GaussianList.mass, Real.log_rpow (by positivity)]
  simp only [mul_one]
  ring

private theorem noise_cross (p : Law ι) (u a : E) :
    Integrable (fun g => loss p (fun _ => u) (a + g)) γ ∧
    (∫ g, loss p (fun _ => u) (a + g) ∂γ) =
      (Module.finrank ℝ E : ℝ) * (1 + log (2*π)) / 2 + ‖a-u‖^2 / 2 := by
  have he (g : E) : loss p (fun _ => u) (a+g) =
      ‖g‖^2/2 + ⟪a-u,g⟫ + (‖a-u‖^2/2 + (Module.finrank ℝ E : ℝ)/2 * log (2*π)) := by
    rw [noise_loss, show a+g-u = a-u+g by abel, norm_add_sq_real]
    ring
  have hi : Integrable (fun g : E => ‖g‖^2) γ :=
    (memLp_two_iff_integrable_sq_norm measurable_id.aestronglyMeasurable).mp IsGaussian.memLp_two_id
  have hj := Resample.inner_int (a-u)
  simp_rw [he]
  refine ⟨((hi.div_const 2).add hj).add (integrable_const _), ?_⟩
  rw [integral_add ((hi.div_const 2).fun_add hj) (integrable_const _),
    integral_add (hi.div_const 2) hj, integral_div, MarkFisher.second,
    Resample.inner_mean, integral_const, probReal_univ, one_smul]
  ring

theorem gaussian_upper (p : Law ι) (x : ι → E) (u : E) :
    gaussian x p.prob ≤ (Module.finrank ℝ E : ℝ) * (1 + log (2*π)) / 2 +
      (∑ i, p.prob i * ‖x i - u‖^2) / 2 := by
  rw [gaussian_eq]
  refine (entropy_le_cross p x (fun _ => u)).trans_eq ?_
  rw [cross, ← Resample.test p x _ (fun i => (noise_cross p u (x i)).1)]
  simp_rw [(noise_cross p u _).2, mul_add, ← mul_div_assoc]
  rw [sum_add_distrib, ← sum_div, ← sum_div, ← sum_mul, p.total, one_mul]

open Resample in
theorem kernel_disc {p : Law ι} (s : Split p α) (x : ι → E) :
    disc s.weight.prob - (∫ y, pdf p x y * disc (kernel s x y).prob) = s.outputInfo x / 2 := by
  let f (y : E) := ∑ a, (kernel s x y).prob a * log ((kernel s x y).prob a)
  have he (y : E) : disc (kernel s x y).prob = -f y := by
    simp [disc, f, Real.negMulLog, ← sum_neg_distrib]
  have hi (i : ι) (a : α) (_ : a ∈ univ) := log_int _ (noise_cont s x i) a
  have ht := test p x f (fun i => integrable_finsetSum _ (hi i))
  have hg (i : ι) : (∫ g, f (x i + g) ∂γ) = ∑ a, logAvg (Resample.noise s x i) a :=
    integral_finsetSum _ (hi i)
  simp_rw [hg] at ht
  simp_rw [he, mul_neg]
  rw [integral_neg, ← ht, output_log]
  ring

private def reveal [DecidableEq ι] (p : Law ι) : Split p ι where
  weight := p
  post i := ⟨fun j => if j = i then 1 else 0, fun j => by split <;> norm_num, by simp⟩
  mix i := by simp

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem reveal_pdf [DecidableEq ι] (p : Law ι) (x : ι → E) (i : ι) (y : E) :
    pdf ((reveal p).post i) x y = GaussianList.pdf 1 (y - x i) := by
  change (∑ j, atom ((reveal p).post i) x j y) = _
  simp [GaussianBlock.atom_eq, reveal]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem reveal_post [DecidableEq ι] (p : Law ι) (x : ι → E) (y : E) :
    (Resample.kernel (reveal p) x y).prob = post p x y := by
  funext i
  change p.prob i * pdf ((reveal p).post i) x y / pdf p x y = atom p x i y / pdf p x y
  rw [reveal_pdf, GaussianBlock.atom_eq]

private theorem reveal_entropy [DecidableEq ι] (p : Law ι) (x : ι → E) (i : ι) :
    gaussian x ((reveal p).post i).prob = gaussian (fun _ => (0:E)) p.prob := by
  rw [gaussian_zero, gaussian_eq]
  unfold Entropy.entropy loss
  simp_rw [reveal_pdf]
  rw [integral_sub_right_eq_self (fun g : E => GaussianList.pdf 1 g * -log (GaussianList.pdf 1 g)),
    GaussianChannel.gaussian_entropy E one_pos, mul_one]
  ring

theorem posterior_disc_int (p : Law ι) (x : ι → E) :
    Integrable (fun y => pdf p x y * disc (post p x y)) := by
  let : IsProbabilityMeasure (output p x) := output_probability p x
  let Q : E → Law ι := fun y => ⟨post p x y, post_nonneg p x y, post_sum p x y⟩
  have hm : Measurable (fun y => (Q y).prob) := by
    have ha (i : ι) : Continuous (atom p x i) := by unfold atom Score.component; fun_prop
    have hd : Continuous (pdf p x) := continuous_finsetSum _ fun i _ => ha i
    exact (continuous_pi fun i => (ha i).div hd fun y => (pdf_pos _ _ _).ne').measurable
  exact (integrable_output p x _).mp
    (integrable_posterior (output p x) Q hm continuous_disc.continuousOn)

/-- The reading reduces discrete entropy by the increase of its
differential entropy over pure noise, even if some input masses vanish. -/
theorem posterior_disc (p : Law ι) (x : ι → E) :
    disc p.prob - (∫ y, pdf p x y * disc (post p x y)) =
      gaussian x p.prob - gaussian (fun _ => (0:E)) p.prob := by
  classical
  have hh := kernel_disc (reveal p) x
  simp_rw [reveal_post, Split.outputInfo, reveal_entropy] at hh
  change disc p.prob - (∫ y, pdf p x y * disc (post p x y)) =
    2 * (gaussian x p.prob - ∑ i, p.prob i * gaussian (fun _ => (0:E)) p.prob) / 2 at hh
  rw [← sum_mul, p.total, one_mul] at hh
  linarith

end Six.Label
