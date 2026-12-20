import Six.FineSymmetry
import Six.CoarseWord
import Six.FineProfile
import Six.EulerEndpoint

/-! A noisy observation of the class mean is a competitor. For a finite
coarsening the cost about the original word is bounded by the cost about
its source label. A finite posterior representation preserves this
upper bound on the cost and the reward in one scalar objective. -/

noncomputable section
namespace Six.FineInformation
open Letters Letters.Entropy Letters.InformationDerivative MeasureTheory Real Finset Six.Label

variable {ι α : Type} [Fintype ι] [Fintype α] {p : Law ι}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem class_comparison (s : Split p α) (z : ι → E) (m : α → E) {δ : ℝ}
    (ho : s.Optimal z (1+δ)) (hd : 0 ≤ δ) :
    (1+δ) * (2 * (gaussian m s.weight.prob -
      ∫ y, pdf p z y * gaussian m (Resample.kernel s z y).prob)) -
    δ * (2 * (disc s.weight.prob -
      ∫ w, pdf s.weight m w * disc (post s.weight m w))) ≤
       (1+δ) * s.outputInfo z - δ * s.inputInfo := by
  let ν := output s.weight m
  let : IsProbabilityMeasure ν := output_probability s.weight m
  let cost (v : α → ℝ) := gaussian z (mixPosterior s v)
  let f (v : α → ℝ) := δ * disc v - (1+δ) * cost v
  have hc : ContinuousOn cost (FiniteLabels.laws α) :=
    (FiniteLabels.continuousOn_entropy z).comp
      (mixPosterior_continuous s).continuousOn (fun _ hv => mixPosterior_mem s hv)
  have hf : ContinuousOn f (FiniteLabels.laws α) :=
    (continuousOn_const.mul continuous_disc.continuousOn).sub (continuousOn_const.mul hc)
  let Q := classPosterior s.weight m
  have hm : Measurable (fun w => (Q w).prob) := (classPosterior_cont s.weight m).measurable
  have hb (a : α) : ∫ w, (Q w).prob a ∂ν = s.weight.prob a :=
    classPosterior_bary s.weight m a
  obtain ⟨β, _, t, -, -, ht⟩ := finite_posterior (p := s.weight) ν Q hm hb hf
  have hi := integrable_posterior ν Q hm continuous_disc.continuousOn
  have hj := integrable_posterior ν Q hm hc
  have he : t.avg f = δ * (∫ w, pdf s.weight m w * disc (post s.weight m w)) -
      (1+δ) * (∫ w, pdf s.weight m w * gaussian z (letterPosterior s m w).prob) := by
    rw [ht]
    unfold f
    rw [integral_sub (hi.const_mul _) (hj.const_mul _), integral_const_mul, integral_const_mul]
    unfold ν
    rw [integral_output, integral_output]
    rfl
  have ht' : (1+δ) * (s.coarsen t).outputInfo z - δ * t.inputInfo =
      2 * ((1+δ)*gaussian z p.prob - δ * disc s.weight.prob + t.avg f) := by
    have hu : t.avg f = δ * (∑ a, t.weight.prob a * disc (t.post a).prob) -
        (1+δ) * (∑ a, t.weight.prob a * gaussian z ((s.coarsen t).post a).prob) := by
      rw [mul_sum, mul_sum, ← sum_sub_distrib]
      apply sum_congr rfl
      intro a _
      change _ * (δ * disc _ - (1+δ)*cost _) =
        δ * (_ * disc _) - (1+δ) * (_ * cost (t.post a).prob)
      ring
    rw [hu, Split.outputInfo, Split.inputInfo]
    change (1+δ) * (2 * (_ - ∑ a, t.weight.prob a * gaussian z ((s.coarsen t).post a).prob))
      - _ = _
    ring
  have h := ho (s.coarsen t)
  rw [show (1:ℝ) + δ - 1 = δ by ring] at h
  have hl := mul_le_mul_of_nonneg_left (s.coarsen_inputInfo_le t) hd
  rw [he] at ht'
  linarith only [ht', h, hl, congrArg ((1+δ) * ·) (entropy_exchange s m z)]

open Letters.Channel Letters.ShiftLaw ProbabilityTheory
variable {n : ℕ} (x : Word n) (s : Split x.p α)

theorem conditional_risk (t : ℝ) (f : Estimator n) :
    let z := units (√t) x.X
    let A (y : Space n) := ∑ a, (Resample.kernel s z y).prob a * ‖f.eval y - x.μ s a‖^2
    Integrable (fun y => pdf x.p z y * A y) ∧
    (∫ y, pdf x.p z y * A y) = risk x s t f := by
  intro z A
  let B (a : α) (y : Space n) := ‖f.eval y - x.μ s a‖^2
  have h (a : α) := integrate_letters (s.post a) z (fun _ => B a)
    (fun i => ((f.lp (z i)).sub (memLp_const (x.μ s a))).norm.integrable_sq)
  have eq (a : α) (y : Space n) :
      ∑ i, atom (s.post a) z i y * B a y = pdf (s.post a) z y * B a y := by
    rw [← sum_mul]
    rfl
  simp_rw [eq] at h
  have he (y : Space n) :
      pdf x.p z y * A y = ∑ a, s.weight.prob a * (pdf (s.post a) z y * B a y) := by
    simp only [A, mul_sum, ← mul_assoc, Resample.joint]
    rfl
  simp_rw [he]
  refine ⟨integrable_finsetSum _ (fun a _ => (h a).1.const_mul _), ?_⟩
  rw [integral_finsetSum _ (fun a _ => (h a).1.const_mul _)]
  simp_rw [integral_const_mul, fun a => (h a).2]
  rfl

end Six.FineInformation
