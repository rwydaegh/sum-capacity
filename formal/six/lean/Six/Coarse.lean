import Six.CoarseMin
import Six.Posterior
import Six.LabelBounds

/-! A coarser label at high powers. First minimize the cost of describing the
input by one of the class means. Resample this description from the noisy
output, then draw the final label from the original fine class alone. All
information quantities are doubled. -/

noncomputable section
namespace Six.Label
open Letters Letters.Entropy Finset Real
open scoped RealInnerProductSpace
variable {ι α : Type} [Fintype ι] [Fintype α] {p : Law ι}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The second resampling. A fresh draw in each class uses only the fine
label and preserves its joint law with the first resampled description. -/
def coarseKernel (s : Split p α) (k : ι → Law α) (u : α) : Law α :=
  avg (s.post u) k

def movement (s : Split p α) (x : ι → E) (k : ι → Law α) : ℝ :=
  risk s.weight (classMean s x) (classMean s x) (coarseKernel s k)

omit [InnerProductSpace ℝ E] in
private theorem test_average (s : Split p α) (m : α → E)
    (k : ι → Law α) (e : ι → ℝ)
    (h : ∀ i r, 0 ≤ e i + 9/256 * ∑ a, (k i).prob a * ‖r - m a‖^2) :
    0 ≤ (∑ i, p.prob i * e i) + 9/256 * risk s.weight m m (coarseKernel s k) := by
  have hw (u : α) : 0 ≤ (∑ i, (s.post u).prob i * e i) +
      9/256 * ∑ a, (coarseKernel s k u).prob a * ‖m u - m a‖^2 := by
    have hh := sum_nonneg (s := univ) fun i _ =>
      mul_nonneg ((s.post u).nonneg i) (h i (m u))
    simp only [mul_add, sum_add_distrib, mul_left_comm ((s.post u).prob _) (9/256),
      ← mul_sum] at hh
    have eq : (∑ a, (coarseKernel s k u).prob a * ‖m u - m a‖^2) =
        ∑ i, (s.post u).prob i * ∑ a, (k i).prob a * ‖m u - m a‖^2 := by
      simp only [coarseKernel, avg, sum_mul, mul_sum, mul_assoc]
      rw [sum_comm]
    rwa [eq]
  have hh := sum_nonneg (s := univ) fun u _ => mul_nonneg (s.weight.nonneg u) (hw u)
  simp only [mul_add, sum_add_distrib, mul_left_comm (s.weight.prob _) (9/256),
    ← mul_sum, s.iterated] at hh
  exact hh

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private theorem residual_cost (s : Split p α) (x : ι → E)
    (ho : s.Optimal x 4) (k : ι → Law α) :
    spread s x / 8 + 13/128 * movement s x k ≤
      2 * (mutualInfo p k - mutualInfo s.weight (coarseKernel s k)) +
        risk p x (classMean s x) k / 8 := by
  have h (u : α) (hu : 0 < s.weight.prob u) (v : E) :
      ∑ i, (s.post u).prob i * exp ⟪v, x i - classMean s x u⟫ ≤ exp (3 * ‖v‖^2 / 2) := by
    simpa only [centered, classMean, show (4:ℝ)-1=3 by norm_num] using
      NoGain.mgf (Split.Optimal.noGain ho hu) (by norm_num) v
  have hw (u : α) :
      s.weight.prob u * ((∑ i, (s.post u).prob i * ‖x i - classMean s x u‖^2)/8 +
        13/128 * ∑ a, (coarseKernel s k u).prob a * ‖classMean s x u - classMean s x a‖^2)
      ≤ s.weight.prob u * (2 * mutualInfo (s.post u) k +
          risk (s.post u) x (classMean s x) k/8) := by
    rcases (s.weight.nonneg u).eq_or_lt with he | hp
    · simp [← he]
    exact mul_le_mul_of_nonneg_left
      (class_cost (s.post u) k x (classMean s x) (classMean s x u) (h u hp)) hp.le
  have hb := sum_le_sum (s := univ) fun u _ => hw u
  have he : (∑ u, s.weight.prob u * risk (s.post u) x (classMean s x) k) =
      risk p x (classMean s x) k := s.iterated _
  simp only [mul_add, sum_add_distrib, mul_left_comm (s.weight.prob _) (13/128),
    mul_left_comm (s.weight.prob _) 2, ← mul_sum, ← mul_div_assoc, ← sum_div, he] at hb
  rw [mutual_chain s k]
  unfold coarseKernel
  rw [add_sub_cancel_left]
  exact hb

/-- For every maximizing label, the second description costs at most
twice the observed information minus the original description cost.
The estimate also includes the change in mean squared prediction error. -/
theorem coarse_label (s : Split p α) (x : ι → E) (ho : s.Optimal x 4) :
    ∃ v : Split s.weight α, v.inputInfo + spread v (classMean s x)/32 ≤
      2 * s.outputInfo x - s.inputInfo := by
  obtain ⟨k, hk⟩ := exists_risk_min p x (classMean s x) s.weight
  have hk0 := hk s.forward
  rw [s.forward_info, forward_risk] at hk0
  have hopt := ho (reverse p k)
  rw [reverse_inputInfo] at hopt
  obtain ⟨k', e, he, ht⟩ := gaussian_posterior p x (classMean s x) k
  have hh : 0 ≤ (∑ i, p.prob i * e i) + 9/256 * movement s x k' :=
    test_average s (classMean s x) k' e ht
  have hr := residual_cost s x ho k'
  have hn : 0 ≤ movement s x k' :=
    sum_nonneg fun u _ => mul_nonneg (s.weight.nonneg u)
      (sum_nonneg fun a _ => mul_nonneg ((coarseKernel s k' u).nonneg a) (sq_nonneg _))
  have hb : mutualInfo s.weight (coarseKernel s k') + movement s x k'/32 ≤
      2 * s.outputInfo x - s.inputInfo := by
    linarith only [hk0, hk k', hopt, he, hh, hr, hn]
  refine ⟨reverse s.weight (coarseKernel s k'), ?_⟩
  rw [reverse_inputInfo]
  exact le_trans (add_le_add le_rfl (div_le_div_of_nonneg_right
    (spread_le_risk s.weight (classMean s x) (classMean s x) (coarseKernel s k'))
    (by norm_num))) hb

/-- Existence of both labels, with no regularity or positivity assumptions
on the input table or its probability vector. -/
theorem exists_coarse_label (p : Law ι) (x : ι → E) :
    ∃ (α : Type) (_ : Fintype α) (s : Split p α) (v : Split s.weight α),
      Fintype.card α ≤ Fintype.card ι + 1 ∧ s.Optimal x 4 ∧
      (∀ a, 0 < s.weight.prob a) ∧ (∀ a, NoGain x 4 (s.post a)) ∧
      v.inputInfo + spread v (classMean s x)/32 ≤ 2 * s.outputInfo x - s.inputInfo := by
  obtain ⟨α, _, s, hc, ho, hp, hn⟩ := exists_optimal_card x 4 p
  obtain ⟨v, hv⟩ := coarse_label s x ho
  exact ⟨α, inferInstance, s, v, hc, ho, hp, hn, hv⟩

end Six.Label
