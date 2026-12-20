import Six.FineScore
import Six.Dual
import Six.SplitInfo

/-! Relative Fisher information contracts more rapidly in a class
whose unit-noise observation carries little information about its
letter. The divergence and Fisher trace are totals over the word. -/

noncomputable section

namespace Six

open Letters Letters.Entropy Letters.ShiftLaw MeasureTheory ProbabilityTheory Finset Real

namespace Heat

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (q : Law ι) (x : ι → E) {s t p ρ : ℝ}

local notation "γ" => stdGaussian E

/-- A bound on the squared maximal correlation with the noisy letter.
The test is centered under the mixture, and the variance used to
generate the observation is one. -/
def Correlation (ρ : ℝ) : Prop :=
  ∀ f : E → E, (∀ i, MemLp (fun z => f (x i + z)) 2 γ) →
    (∑ i, q.prob i • (∫ z, f (x i + z) ∂γ)) = 0 →
    (∑ i, q.prob i * ‖∫ z, f (x i + z) ∂γ‖ ^ 2) ≤
      ρ * ∑ i, q.prob i * ∫ z, ‖f (x i + z)‖ ^ 2 ∂γ

/-- Sharp contraction with scalar noise variances s and t. The
correlation assumption uses the later experiment in standard units. -/
theorem fine_heat (hp : 0 ≤ p) (hs : 0 < s) (hst : s ≤ t) (hρ : 0 ≤ ρ)
    (hx : ∑ i, q.prob i • x i = 0) (hm : Correlation q (units (√t) x) ρ) :
    (p+t)^2 * J q x t (p+t) ≤ (ρ + (1 - ρ) * (s/t)) * ((p+s)^2 * J q x s (p+s)) := by
  rcases hst.eq_or_lt with rfl | hst
  · rw [div_self hs.ne', mul_one, add_sub_cancel, one_mul]
  have hz : (∑ i, q.prob i • units (√t) x i) = 0 := by
    simp_rw [units, smul_comm (q.prob _) (√t)⁻¹, ← smul_sum, hx, smul_zero]
  exact FineScore.contraction q x hs hst hp hρ
    (hm (FineScore.rel q (units (√t) x) ((p+t) * (√t)⁻¹) (√t))
      (FineScore.value_lp q _ _ _) (FineScore.value_mean q _ _ _ hz))

theorem fine_unit (hp : 0 ≤ p) (hs : 0 < s) (hs1 : s ≤ 1)
    (hx : ∑ i, q.prob i • x i = 0) (hm : Correlation q x (3/4)) :
    (1+p)^2 * J q x 1 (p+1) / ((p+s)^2 * (1-(1-s)/4)) ≤ J q x s (p+s) := by
  have he : units (√1) x = x := by ext i; simp [units]
  have h := fine_heat q x hp hs hs1 (by norm_num : (0:ℝ) ≤ 3/4) hx (he.symm ▸ hm)
  have hc : 0 < 1 - (1-s)/4 := by linarith
  rw [div_le_iff₀ (by positivity)]
  rw [add_comm 1 p]
  exact h.trans_eq (by ring)

end Heat

namespace Label

variable {ι : Type} [Fintype ι] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {q : Law ι} {x : ι → E} {c : ℝ}

/-- The optimization condition survives centering a posterior class. -/
theorem NoGain.translate (h : NoGain x c q) (m : E) :
    NoGain (fun i => x i - m) c q := by
  intro β _ t
  have he : t.outputInfo (fun i => x i - m) = t.outputInfo x := by
    simp only [Split.outputInfo, gaussian_eq, entropy_sub]
  rw [he]
  exact h t

theorem NoGain.heat_correlation (h : NoGain x c q) (hc : 1 < c) :
    Heat.Correlation q x ((c - 1) / c) :=
  fun f hf h0 => h.dual hc f hf h0

theorem NoGain.delta {δ : ℝ} (h : NoGain x (1+δ) q) (hδ : 0 < δ) :
    Heat.Correlation q x δ := by
  intro f hf h0
  refine (h.dual (by linarith) f hf h0).trans (mul_le_mul_of_nonneg_right ?_ ?_)
  · rw [add_sub_cancel_left]
    exact div_le_self hδ.le (by linarith)
  · exact sum_nonneg fun i _ =>
      mul_nonneg (q.nonneg i) (integral_nonneg fun _ => sq_nonneg _)

end Label

namespace Heat

variable {ι : Type} [Fintype ι] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (q : Law ι) (x : ι → E) {s t p δ : ℝ}

/-- The bound used when integrating over a short initial interval. -/
theorem fine_delta (hp : 0 ≤ p) (hs : 0 < s) (hst : s ≤ t) (hδ : 0 ≤ δ)
    (hx : ∑ i, q.prob i • x i = 0) (hm : Correlation q (units (√t) x) δ) :
    (p+t)^2 * J q x t (p+t) ≤ (δ + s/t) * ((p+s)^2 * J q x s (p+s)) := by
  have ht := hs.trans_le hst
  refine (fine_heat q x hp hs hst hδ hx hm).trans ?_
  exact mul_le_mul_of_nonneg_right
    (add_le_add le_rfl (mul_le_of_le_one_left (by positivity) (sub_le_self _ hδ)))
    (mul_nonneg (sq_nonneg _) (J_nonneg q x hs (by positivity)))

/-- At the optimizing weight four, the exact coefficient is
1 - (1-s)/4. -/
theorem fine_correlation (hp : 0 ≤ p) (hs : 0 < s) (hs1 : s ≤ 1)
    (hx : ∑ i, q.prob i • x i = 0) (hm : Label.NoGain x 4 q) :
    (1+p)^2 * J q x 1 (p+1) / ((p+s)^2 * (1-(1-s)/4)) ≤ J q x s (p+s) := by
  apply fine_unit q x hp hs hs1 hx
  simpa only [show (4:ℝ)-1 = 3 by norm_num] using hm.heat_correlation (by norm_num)

/-- A posterior class can be centered after optimizing the label. -/
theorem fine_correlation_offset (m : E) (hp : 0 ≤ p) (hs : 0 < s) (hs1 : s ≤ 1)
    (hx : ∑ i, q.prob i • x i = 0) (hm : Label.NoGain (fun i => x i + m) 4 q) :
    (1+p)^2 * J q x 1 (p+1) / ((p+s)^2 * (1-(1-s)/4)) ≤ J q x s (p+s) := by
  apply fine_correlation q x hp hs hs1 hx
  intro β _ t
  simpa only [add_sub_cancel_right] using hm.translate m t

/-- The comparison expressed directly in derivatives of doubled
divergence, with the endpoint estimate in the same normalization. -/
theorem fine_derivative (hp : 0 ≤ p) (hs : 0 < s) (hs1 : s ≤ 1)
    (hx : ∑ i, q.prob i • x i = 0) (hm : Label.NoGain x 4 q) :
    (1+p)^2 * J q x 1 (p+1) / ((p+s)^2 * (1-(1-s)/4)) ≤
      -deriv (fun u => D q x u (p+u)) s ∧
    D q x 1 (p+1) ≤ (1+p) * J q x 1 (p+1) := by
  rw [(D_derivative q x hs (by positivity : 0 < p+s)).deriv, neg_neg, add_comm 1 p]
  exact ⟨by simpa only [add_comm 1 p] using fine_correlation q x hp hs hs1 hx hm,
    D_le_mul_J q x one_pos (by positivity)⟩

end Heat

end Six
