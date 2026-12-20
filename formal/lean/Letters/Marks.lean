import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Scalar probability estimates for the public marks in Proposition 3.
Here b is the threshold and x is the natural logarithm of the list size. -/
noncomputable section

namespace Letters.Marks
open Real MeasureTheory ProbabilityTheory
open scoped NNReal

def mark (x b z : ℝ) : ℝ := (1 + exp (2*x*(b-z)))⁻¹

variable {x b z : ℝ}

theorem mark_pos (x b z : ℝ) : 0 < mark x b z := by unfold mark; positivity

theorem mark_le_one (x b z : ℝ) : mark x b z ≤ 1 := by
  unfold mark
  exact inv_le_one_of_one_le₀ (le_add_of_nonneg_right (exp_pos _).le)

/-- Split at the threshold. On the lower side the logistic decays faster
than the exponential used to integrate against the normal law. -/
theorem envelope (hb : 0 ≤ b) (hx : b ≤ 2*x) (z : ℝ) :
    mark x b z ≤ exp (b*(z-b)) := by
  rcases le_total b z with h|h
  · exact (mark_le_one _ _ _).trans (one_le_exp (mul_nonneg hb (sub_nonneg.mpr h)))
  · unfold mark
    have hh := inv_anti₀ (exp_pos (2*x*(b-z)))
      (le_add_of_nonneg_left (show 0 ≤ (1:ℝ) by norm_num))
    rw [← exp_neg] at hh
    exact hh.trans (exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_right hx (sub_nonneg.mpr h)]))

theorem miss_mark (hx : 0 ≤ x) (hz : b+1 ≤ z) :
    1 - mark x b z ≤ exp (-(2*x)) := by
  let d := exp (2*x*(b-z))
  have hd : 0 < d := exp_pos _
  have he : 1 - mark x b z ≤ d := by
    change 1 - (1+d)⁻¹ ≤ d
    rw [inv_eq_one_div, sub_le_comm, le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg d]
  exact he.trans (exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_left hz hx]))

theorem mark_integrable (x b : ℝ) :
    Integrable (mark x b) (gaussianReal 0 1) := by
  refine (integrable_const (μ := gaussianReal 0 1) (1:ℝ)).mono'
    (show Continuous (mark x b) by
      unfold mark
      have h : Continuous (fun z : ℝ => 1 + exp (2*x*(b-z))) := by fun_prop
      exact h.inv₀ (fun z => (show (0:ℝ) < 1 + exp (2*x*(b-z)) by positivity).ne')).aestronglyMeasurable ?_
  filter_upwards with z
  rw [Real.norm_eq_abs, abs_of_pos (mark_pos _ _ _)]
  exact mark_le_one x b z

/-- Equation for the probability of marking the chosen index. -/
theorem mark_probability (hb : 0 ≤ b) (hx : b ≤ 2*x) :
    (∫ z, mark x b z ∂gaussianReal 0 1) ≤ exp (-(b^2)/2) := by
  have he := (integrable_exp_mul_gaussianReal (μ := 0) (v := 1) b).const_mul
    (exp (-(b^2)))
  have ht := integral_mono (mark_integrable x b) he (fun z => by
    change mark x b z ≤ exp (-(b^2)) * exp (b*z)
    rw [← exp_add, show -(b^2) + b*z = b*(z-b) by ring]
    exact envelope hb hx z)
  rw [integral_const_mul] at ht
  change _ ≤ exp (-(b^2)) * mgf (fun z => z) (gaussianReal 0 1) b at ht
  rw [mgf_fun_id_gaussianReal, ← exp_add] at ht
  norm_num at ht
  convert ht using 2
  ring

theorem mark_variance (hb : 0 ≤ b) (hx : b ≤ 2*x) :
    (∫ z, mark x b z * (1-mark x b z) ∂gaussianReal 0 1) ≤ exp (-(b^2)/2) := by
  have hi := mark_integrable x b
  have h : ∀ z, mark x b z * (1-mark x b z) ≤ mark x b z :=
    fun z => mul_le_of_le_one_right (mark_pos x b z).le
      (sub_le_self _ (mark_pos _ _ _).le)
  have he : Integrable (fun z => mark x b z * (1-mark x b z)) (gaussianReal 0 1) := by
    refine hi.mono' (hi.aestronglyMeasurable.mul
      (aestronglyMeasurable_const.sub hi.aestronglyMeasurable)) ?_
    filter_upwards with z
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mark_pos x b z).le
      (sub_nonneg.mpr (mark_le_one x b z)))]
    exact h z
  exact (integral_mono he hi h).trans (mark_probability hb hx)

/-- Both one-dimensional projection bounds. -/
theorem gaussian_tails {v : ℝ≥0} (hv : 0 < (v:ℝ)) {r : ℝ} (hr : 0 ≤ r) :
    (gaussianReal 0 v).real {z | r ≤ z} ≤ exp (-(r^2)/(2*v)) ∧
    (gaussianReal 0 v).real {z | z ≤ -r} ≤ exp (-(r^2)/(2*v)) := by
  have h := measure_ge_le_exp_mul_mgf (X := fun z : ℝ => z) r (div_nonneg hr hv.le)
    (integrable_exp_mul_gaussianReal (μ := 0) (v := v) (r/v))
  have k := measure_le_le_exp_mul_mgf (X := fun z : ℝ => z) (-r)
    (neg_nonpos.mpr (div_nonneg hr hv.le))
    (integrable_exp_mul_gaussianReal (μ := 0) (v := v) (-(r/v)))
  rw [mgf_fun_id_gaussianReal, ← exp_add] at h k
  constructor
  · exact h.trans_eq (congrArg exp (by field_simp; ring))
  · exact k.trans_eq (congrArg exp (by field_simp; ring))

section Receiver

variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ]

/-- The selected direction must be the unique unmarked projection above
the threshold. The quantity Z is the private projection and W is the
remaining projection on each direction. -/
def success (j : ι) (m : ι → Ω → Prop) (Z W : ι → Ω → ℝ) (b : ℝ) (ω : Ω) : Prop :=
  (¬ m j ω ∧ b+2 < Z j ω + W j ω) ∧
  ∀ i, i ≠ j → ¬ m i ω → Z i ω + W i ω ≤ b+2

/-- This bound uses no independence between the error events. The last
two terms use the laws before conditioning on the marks. The first
hypothesis gives the joint probability of an unmarked large projection
by conditioning on that projection. -/
theorem error_bound (j : ι) (m : ι → Ω → Prop) (Z W : ι → Ω → ℝ)
    {v w : ℝ≥0} (hv : 0 < (v:ℝ)) (hw : 0 < (w:ℝ))
    (hb : 0 ≤ b) (hx : b ≤ 2*x)
    (hu : ∀ i, μ.real {ω | ¬ m i ω ∧ b+1 < Z i ω} =
      ∫ z in Set.Ioi (b+1), 1 - mark x b z ∂gaussianReal 0 1)
    (hm : μ.real {ω | m j ω} = ∫ z, mark x b z ∂gaussianReal 0 1)
    (hg : ∀ i, i ≠ j → HasLaw (W i) (gaussianReal 0 v) μ)
    (signal noise : Ω → ℝ)
    (he : ∀ ω, Z j ω + W j ω = signal ω + noise ω)
    (hn : HasLaw noise (gaussianReal 0 w) μ)
    {r c : ℝ} (hr : 0 ≤ r) (hs : μ.real {ω | signal ω < b+2+r} ≤ c) :
    μ.real {ω | ¬ success j m Z W b ω} ≤
      Fintype.card ι * (exp (-(2*x)) + exp (-1/(2*v))) +
        exp (-(b^2)/2) + c + exp (-(r^2)/(2*w)) := by
  classical
  let A (i : ι) := {ω | ¬ m i ω ∧ b+1 < Z i ω}
  let B (i : ι) := {ω | i ≠ j ∧ 1 ≤ W i ω}
  have ha (i : ι) : μ.real (A i) ≤ exp (-(2*x)) := by
    change μ.real {ω | ¬ m i ω ∧ b+1 < Z i ω} ≤ _
    rw [hu]
    have hi := (integrable_const (μ := gaussianReal 0 1) (1:ℝ)).sub' (mark_integrable x b)
    have h := integral_mono_ae (hi.integrableOn (s := Set.Ioi (b+1)))
      (integrable_const (exp (-(2*x)))) (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
        exact miss_mark (by linarith) (le_of_lt hz))
    refine h.trans ?_
    rw [setIntegral_const, smul_eq_mul]
    exact mul_le_of_le_one_left (exp_pos _).le ((measureReal_mono (Set.subset_univ _)).trans (by simp))
  have hh (i : ι) : μ.real (B i) ≤ exp (-1/(2*v)) := by
    by_cases h : i = j
    · simp [B,h,(exp_pos _).le]
    have hu' := (hg i h).measureReal_eq (p := fun z => 1 ≤ z) measurableSet_Ici
    simp only [B, h, ne_eq, not_false_eq_true, true_and]
    rw [hu']
    simpa only [one_pow] using (gaussian_tails hv (r := 1) zero_le_one).1
  have hf : μ.real (⋃ i, A i ∪ B i) ≤
      Fintype.card ι * (exp (-(2*x)) + exp (-1/(2*v))) := by
    refine (measureReal_iUnion_fintype_le _).trans ?_
    have ht (i : ι) := (measureReal_union_le (μ := μ) (A i) (B i)).trans
      (add_le_add (ha i) (hh i))
    simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using
      Finset.sum_le_sum (s := Finset.univ) (fun i _ => ht i)
  have he' : μ.real {ω | noise ω ≤ -r} ≤ exp (-(r^2)/(2*w)) := by
    rw [hn.measureReal_eq (p := fun z => z ≤ -r) measurableSet_Iic]
    exact (gaussian_tails hw hr).2
  have hj := hm.trans_le (mark_probability hb hx)
  have add {a b : Set Ω} {s t : ℝ} (ha : μ.real a ≤ s) (hb : μ.real b ≤ t) :
      μ.real (a ∪ b) ≤ s+t := (measureReal_union_le _ _).trans (add_le_add ha hb)
  refine (measureReal_mono ?_).trans (add (add (add hf hj) hs) he')
  intro ω h
  by_contra hn'
  simp only [Set.mem_union,Set.mem_iUnion,Set.mem_ofPred_eq,not_or,not_exists] at hn'
  refine h ⟨⟨hn'.1.1.2,?_⟩,?_⟩
  · rw [he]
    linarith only [hn'.1.2,hn'.2]
  · intro i hij hmi
    have e := hn'.1.1.1 i
    have l : Z i ω ≤ b+1 := le_of_not_gt fun h' => e.1 ⟨hmi,h'⟩
    have k : W i ω < 1 := lt_of_not_ge fun h' => e.2 ⟨hij,h'⟩
    linarith

end Receiver

end Letters.Marks
