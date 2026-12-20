import Mathlib.Analysis.Real.Pi.Bounds
import Six.LabelIntegral
import Six.Posterior
import Six.Dual

/-! Let a Gaussian observation W see the class means and an independent
Gaussian observation Y see the original letter. We evaluate their joint
entropy in both orders, with the two actual posterior laws. -/

noncomputable section
namespace Six.FineInformation
open Letters Letters.Entropy Letters.InformationDerivative MeasureTheory Real Finset Six.Label

variable {ι α : Type} [Fintype ι] [Fintype α] {p : Law ι}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def classPosterior (p : Law α) (m : α → E) (w : E) : Law α :=
  ⟨post p m w, post_nonneg p m w, post_sum p m w⟩

def letterPosterior (s : Split p α) (m : α → E) (w : E) : Law ι :=
  avg (classPosterior s.weight m w) s.post

def mixPosterior (s : Split p α) (v : α → ℝ) (i : ι) : ℝ :=
  ∑ a, v a * (s.post a).prob i

theorem mixPosterior_continuous (s : Split p α) : Continuous (mixPosterior s) := by
  unfold mixPosterior
  fun_prop

theorem mixPosterior_mem (s : Split p α) {v : α → ℝ} (hv : v ∈ FiniteLabels.laws α) :
    mixPosterior s v ∈ FiniteLabels.laws ι := by
  let q := avg (⟨v,hv.1,hv.2⟩ : Law α) s.post
  exact ⟨q.nonneg, q.total⟩

private theorem pdf_cont (p : Law ι) (x : ι → E) : Continuous (pdf p x) := by
  unfold Entropy.pdf Score.density Score.component
  fun_prop

theorem classPosterior_cont (p : Law α) (m : α → E) :
    Continuous (fun w => (classPosterior p m w).prob) := by
  refine continuous_pi fun i => ?_
  exact (show Continuous (atom p m i) by unfold atom Score.component; fun_prop).div
    (pdf_cont p m) fun w => (pdf_pos _ _ _).ne'

theorem letterPosterior_cont (s : Split p α) (m : α → E) :
    Continuous (fun w => (letterPosterior s m w).prob) :=
  (mixPosterior_continuous s).comp (classPosterior_cont s.weight m)

theorem conditional_cont (s : Split p α) (z : ι → E) :
    Continuous (fun y => (Resample.kernel s z y).prob) := by
  refine continuous_pi fun a => ?_
  exact (continuous_const.mul (pdf_cont (s.post a) z)).div
    (pdf_cont p z) fun y => (pdf_pos _ _ _).ne'

private theorem pdf_bound (p : Law ι) (x : ι → E) (y : E) : pdf p x y ≤ 1 := by
  have hm : 1 ≤ GaussianList.mass E 1 := by
    exact Real.one_le_rpow (by linarith [Real.pi_gt_three]) (by positivity)
  change ∑ i, atom p x i y ≤ 1
  refine (sum_le_sum (s := univ) (g := p.prob) (fun i _ => ?_)).trans_eq p.total
  rw [GaussianBlock.atom_eq]
  refine mul_le_of_le_one_right (p.nonneg i) ?_
  exact (div_le_one (zero_lt_one.trans_le hm)).mpr
    ((Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (sq_nonneg _)) (by norm_num))).trans hm)

theorem posterior_swap (s : Split p α) (m : α → E) (z : ι → E) (w y : E) :
    pdf s.weight m w * pdf (letterPosterior s m w) z y =
      pdf p z y * pdf (Resample.kernel s z y) m w := by
  have h (u : Law α) :
      pdf (avg u s.post) z y = ∑ a, u.prob a * pdf (s.post a) z y := by
    simp only [← FiniteLabels.density_eq, FiniteLabels.density, avg, sum_mul, mul_sum, mul_assoc]
    rw [sum_comm]
  unfold letterPosterior
  rw [h, mul_sum]
  change _ = _ * ∑ a, atom (Resample.kernel s z y) m a w
  rw [mul_sum]
  refine sum_congr rfl fun a _ => ?_
  change pdf s.weight m w * (post s.weight m w a * _) = _
  rw [← mul_assoc, pdf_post, GaussianBlock.atom_eq, GaussianBlock.atom_eq,
    ← mul_assoc, Resample.joint]
  ring

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem classPosterior_bary (p : Law α) (m : α → E) (a : α) :
    (∫ w, (classPosterior p m w).prob a ∂output p m) = p.prob a := by
  rw [integral_output]
  simp only [classPosterior, pdf_post, integral_atom]

theorem weighted_entropy_int (p : Law ι) (x : ι → E)
    (q : E → Law α) (hq : Continuous (fun w => (q w).prob)) (z : α → E) :
    Integrable (fun w => pdf p x w * gaussian z (q w).prob) := by
  let : IsProbabilityMeasure (output p x) := output_probability p x
  rw [← integrable_output]
  exact integrable_posterior (output p x) q hq.measurable (FiniteLabels.continuousOn_entropy z)

private theorem row_entropy (a : ℝ) (q : Law ι) (z : ι → E) :
    Integrable (fun y => negMulLog (a * pdf q z y)) ∧
    (∫ y, negMulLog (a * pdf q z y)) = negMulLog a + a * gaussian z q.prob := by
  have h (y : E) : negMulLog (a * pdf q z y) =
      pdf q z y * negMulLog a + a * (pdf q z y * loss q z y) := by
    rw [negMulLog_mul]
    unfold negMulLog loss
    ring
  simp_rw [h]
  have h1 := (integrable_pdf q z).mul_const (negMulLog a)
  have h2 := (integrable_pdf_loss q z z).const_mul a
  refine ⟨h1.add h2, ?_⟩
  rw [integral_add h1 h2, integral_mul_const, integral_pdf, one_mul, integral_const_mul,
    gaussian_eq]
  rfl

private theorem neg_integrable (p : Law ι) (z : ι → E) :
    Integrable (fun y => negMulLog (pdf p z y)) := by
  simpa only [negMulLog, neg_mul, loss, mul_neg] using integrable_pdf_loss p z z

private theorem int_neg (p : Law ι) (z : ι → E) :
    (∫ y, negMulLog (pdf p z y)) = gaussian z p.prob := by
  rw [gaussian_eq, Entropy.entropy]
  simp only [negMulLog, neg_mul, loss, mul_neg]

private theorem joint_integrable (s : Split p α) (m : α → E) (z : ι → E) :
    Integrable (Function.uncurry (fun w y =>
      negMulLog (pdf s.weight m w * pdf (letterPosterior s m w) z y)))
        (volume.prod volume) := by
  have h : Continuous (fun t : E × E =>
      pdf (letterPosterior s m t.1) z t.2) := by
    change Continuous (fun t : E × E =>
      ∑ i, atom (letterPosterior s m t.1) z i t.2)
    simp_rw [GaussianBlock.atom_eq]
    refine continuous_finsetSum _ fun i _ => Continuous.mul
      ((continuous_apply i).comp ((letterPosterior_cont s m).comp continuous_fst)) ?_
    exact (GaussianList.continuous_pdf 1).comp (continuous_snd.sub continuous_const)
  have hc := Real.continuous_negMulLog.comp (((pdf_cont s.weight m).comp continuous_fst).mul h)
  refine (integrable_prod_iff hc.aestronglyMeasurable).mpr
    ⟨ae_of_all _ fun w => (row_entropy (pdf s.weight m w) (letterPosterior s m w) z).1, ?_⟩
  have hn (w y : E) : 0 ≤
      negMulLog (pdf s.weight m w * pdf (letterPosterior s m w) z y) :=
    Real.negMulLog_nonneg (mul_nonneg (pdf_pos _ _ _).le (pdf_pos _ _ _).le)
      ((mul_le_of_le_one_left (pdf_pos _ _ _).le (pdf_bound _ _ _)).trans (pdf_bound _ _ _))
  refine ((neg_integrable s.weight m).add
    (weighted_entropy_int s.weight m _ (letterPosterior_cont s m) z)).congr ?_
  filter_upwards with w
  change negMulLog (pdf s.weight m w) + pdf s.weight m w * gaussian z (letterPosterior s m w).prob =
    ∫ y, ‖negMulLog (pdf s.weight m w * pdf (letterPosterior s m w) z y)‖
  simp_rw [Real.norm_of_nonneg (hn w _)]
  exact (row_entropy _ _ _).2.symm

theorem entropy_exchange (s : Split p α) (m : α → E) (z : ι → E) :
    gaussian m s.weight.prob + (∫ w, pdf s.weight m w *
        gaussian z (letterPosterior s m w).prob) =
      gaussian z p.prob + (∫ y, pdf p z y * gaussian m (Resample.kernel s z y).prob) := by
  have h := integral_integral_swap (joint_integrable s m z)
  have he (y : E) : (∫ w, negMulLog (pdf s.weight m w * pdf (letterPosterior s m w) z y)) =
      negMulLog (pdf p z y) + pdf p z y * gaussian m (Resample.kernel s z y).prob := by
    simp_rw [posterior_swap]
    exact (row_entropy _ _ _).2
  simp_rw [he, fun w => (row_entropy (pdf s.weight m w) (letterPosterior s m w) z).2] at h
  rw [integral_add (neg_integrable _ _) (weighted_entropy_int _ _ _ (letterPosterior_cont s m) z),
    integral_add (neg_integrable _ _) (weighted_entropy_int _ _ _ (conditional_cont s z) m),
    int_neg, int_neg] at h
  exact h

end Six.FineInformation
