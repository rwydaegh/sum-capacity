import Letters.Pattern
import Letters.Delta
import Letters.IndexRate
import Letters.MarkedPhase

/-! The analytic estimates for the long letter. The remaining channel
interpretation is stated at finite n: identify the marked rows and the
averaged feasible law. -/
noncomputable section

namespace Letters.LongLetter
open Filter Real MeasureTheory ProbabilityTheory Comparison Price Detection
  Scaling Separation MarkedPhase IndexRate
open scoped Topology

abbrev ListSpace (k n : ℕ) := Index k n → Space n

def lists (k n : ℕ) : Measure (ListSpace k n) :=
  Measure.pi (fun _ : Index k n => stdGaussian (Space n))

instance lists_prob (k n : ℕ) : IsProbabilityMeasure (lists k n) := by
  unfold lists
  infer_instance

def gap (g : ℝ) (k n : ℕ) (v : ListSpace k n) :=
  Delta.deficit (x k n) (threshold (β k) (x k n))
    (fun i => Projection.direction (axis n) (v i)) (w g k n) g

def difference (g : ℝ) (k n : ℕ) := L g - ∫ v, gap g k n v ∂lists k n

variable {g : ℝ} {k : ℕ}

theorem eventually_parameters (hk : 3 ≤ k) (hg : 0 < g) (hg1 : g < 1) :
    ∀ᶠ n in atTop, g⁻¹ ≤ w g k n ∧ 4 * log (x k n) ≤ √(x k n) ∧
      3 * g⁻¹ ≤ x k n * A g := by
  have hh : Tendsto (fun n => (4 * log (x k n))^2 / (x k n)) atTop (𝓝 0) := by
    have hu := (Real.isLittleO_pow_log_id_atTop (n := 2)).tendsto_div_nhds_zero.comp (x_top hk)
    simpa [mul_pow, Function.comp_def, mul_div_assoc] using hu.const_mul ((4:ℝ)^2)
  filter_upwards [large hk, hh.eventually (gt_mem_nhds zero_lt_one),
    ((q_top hk).const_mul_atTop hg).eventually (eventually_ge_atTop g⁻¹),
    ((x_top hk).atTop_mul_const (A_pos hg hg1)).eventually (eventually_ge_atTop (3*g⁻¹))]
    with n h hn hq ha
  have hx : 0 < x k n := by linarith [h.size]
  have hs : 0 < s k n := (signal h).1
  have hu : 2 * s k n ^ 2 ≤ 1 :=
    (small_variance h).trans (div_le_self zero_le_one (by nlinarith [h.size]))
  refine ⟨?_, le_sqrt_of_sq_le ((div_lt_one hx).mp hn).le, ha⟩
  rw [w,le_div_iff₀ (by positivity)]
  exact (mul_le_of_le_one_right (by positivity) (show s k n ^ 2 ≤ 1 by linarith)).trans hq

theorem pointwise (hk : 3 ≤ k) (hg : 0 < g) (hg1 : g < 1) :
    ∀ᶠ n in atTop, ∀ v : ListSpace k n, 0 ≤ gap g k n v ∧
      gap g k n v ≤ A g * (1 + 4 / x k n) / w g k n := by
  filter_upwards [large hk, eventually_parameters hk hg hg1, eventually_gt_atTop 0]
    with n hl h hn
  obtain ⟨hw,hs,hx⟩ := h
  have hr : (Fintype.card (Index k n) : ℝ) / Module.finrank ℝ (Space n) =
      exp (β k * x k n) := by
    rw [← log_ratio hk hn, exp_log (by unfold Q; positivity)]
    simp [Index,Space,Q]
  intro v
  exact Delta.bounds (fun i => Projection.direction (axis n) (v i))
    (fun _ => Projection.norm_direction (axis_unit hn) _) hg hg1 hw
    (by simpa [Space] using hl) hs hr hx

theorem measurable_loss (k n : ℕ) (ρ c : ℝ) : Measurable (fun v : ListSpace k n =>
    MarkPrediction.loss (x k n) (threshold (β k) (x k n))
      (fun i => Projection.direction (axis n) (v i)) ρ c) := by
  let e (v : ListSpace k n) (i : Index k n) := Projection.direction (axis n) (v i)
  let p := fun d (v : ListSpace k n) (ω : Space n × Space n) =>
    Marks.likelihood (x k n) (threshold (β k) (x k n)) (e v) d ω.1
  have hp (d : Index k n → Bool) : Measurable (Function.uncurry (p d)) := by
    have hu (i : Index k n) : Measurable (fun u : ListSpace k n × (Space n × Space n) =>
        inner ℝ (e u.1 i) u.2.1) :=
      ((Projection.measurable_direction (axis n)).comp
        ((measurable_pi_apply i).comp measurable_fst)).inner measurable_snd.fst
    have hf (i : Index k n) : Measurable (Marks.bitProb (x k n) (threshold (β k) (x k n)) (d i)) := by
      unfold Marks.bitProb Marks.mark
      cases d i <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> fun_prop
    exact Finset.measurable_prod Finset.univ fun i _ => (hf i).comp (hu i)
  have hm : MarkPrediction.observed (Space n) ρ c ≤
      (inferInstance : MeasurableSpace (Space n × Space n)) :=
    (show Measurable (MarkMoment.noisy (E := Space n) ρ c) by unfold MarkMoment.noisy; fun_prop).comap_le
  exact Pattern.entropy_change (μ := MarkMoment.pair (Space n)) hm p hp
    (fun _ _ _ => (Marks.likelihood_pos _ _ _ _ _).le) (fun _ _ => Marks.likelihood_sum _ _ _ _)

theorem measurable_gap (g : ℝ) (k n : ℕ) : Measurable (gap g k n) := by
  let e (v : ListSpace k n) (i : Index k n) := Projection.direction (axis n) (v i)
  have ht (t : ℝ) : Measurable (fun v =>
      Delta.penalty (x k n) (threshold (β k) (x k n)) (e v) (w g k n) t) :=
    (measurable_const.mul (measurable_loss k n _ _)).div_const _
  exact (measurable_const.add (ht g⁻¹)).sub (ht 1)

theorem integrable_gap (hk : 3 ≤ k) (hg : 0 < g) (hg1 : g < 1) :
    ∀ᶠ n in atTop, Integrable (gap g k n) (lists k n) := by
  filter_upwards [pointwise hk hg hg1] with n h
  refine (integrable_const (A g * (1 + 4 / x k n) / w g k n)).mono'
    (measurable_gap g k n).aestronglyMeasurable ?_
  filter_upwards with v
  rw [Real.norm_of_nonneg (h v).1]
  exact (h v).2

/-- Only the marked row formulas need a channel-specific justification.
The three normalized information terms are computed from concrete laws. -/
structure Marked (g : ℝ) (k n : ℕ) (z : Rows) : Prop where
  valid : z.Valid
  S : z.S = log (Sharp.B₁ g (P k n) (Q k n)) - e₁ g k n
  T : z.T = log (Sharp.B₂ g (P k n) (Q k n)) - e₂ g k n + difference g k n
  D : z.D = log (1 + g * P k n) + difference g k n + IndexRate.rate g k n

theorem inputs (hk : 3 ≤ k) (hg : 0 < g) (hg1 : g < 1) {y : ℕ → Rows}
    (hy : ∀ᶠ n in atTop, Marked g k n (y n)) :
    Construction.Inputs (data g k y) (g⁻¹-g) (L g) (A g) (m₀ g) (β k) := by
  refine MarkedPhase.inputs (δ := difference g k) hg hg1 hk ?_ (IndexRate.limit hk hg)
  filter_upwards [hy,pointwise hk hg hg1,integrable_gap hk hg hg1] with n h hp hi
  refine ⟨h.valid,h.S,h.T,h.D,?_,?_⟩
  · rw [difference,sub_sub_cancel]
    exact integral_nonneg fun v => (hp v).1
  · rw [difference,sub_sub_cancel]
    exact (integral_mono hi (integrable_const _) (fun v => (hp v).2)).trans_eq
      (by simp)

theorem split (hk : 3 ≤ k) (hg : 0 < g) (hg1 : g < 1) {y : ℕ → Rows}
    (hy : ∀ᶠ n in atTop, Marked g k n (y n)) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∃ t : Rates, (data g k y n).rows.Allows t ∧
      P k n * (Separation.U g k n - t.sum) ≤ A g / 4 + α g * m₀ g * (1 + L g * β k) + ε := by
  filter_upwards [Construction.eventually_witness (inputs hk hg hg1 hy) ε hε] with n h
  rw [pq hk]
  exact h

open Averaging

def Realizes (laws : Family) (g : ℝ) : Prop :=
  ∀ᶠ k in atTop, ∃ y : ℕ → Rows, ∀ᶠ n in atTop,
    Marked g k n (y n) ∧ BddAbove (sums (laws n) (P k n) (Q k n)) ∧
      ∃ s ∈ laws n, Feasible s (P k n) (Q k n) ∧ average s = (data g k y n).rows

variable {laws : Family}

theorem list_inputs (hg : 0 < g) (hg1 : g < 1) (h : Realizes laws g) : ListInputs laws g := by
  filter_upwards [h,eventually_ge_atTop 3] with k hh hk
  obtain ⟨y,hy⟩ := hh
  refine ⟨data g k y,inputs hk hg hg1 (hy.mono fun _ hn => hn.1),?_⟩
  filter_upwards [hy] with n hn
  exact ⟨(pq hk n).symm,rfl,hn.2⟩

theorem separation (hg : 0 < g) (hg1 : g < 1) (hl : Realizes laws g) (hs : ShortInputs laws g) :
    ∀ᶠ k : ℕ in atTop, ∀ j : ℕ, 0 < j → 128*j ≤ k →
      lower (fun n => P k n *
        (value laws n (P k n) (Q k n) - value laws j (P k n) (Q k n))) (gain g / k) :=
  conditional_gap hg hg1 (list_inputs hg hg1 hl) hs

end Letters.LongLetter
