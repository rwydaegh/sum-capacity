import Six.WeakFrame

/-!
# Weighted power from the full receiver divergence

Inflating each selected reference variance by a factor 1 + w costs at
most w in the logarithmic term. The reciprocal variance decreases by
at least w/(2H) when 0 ≤ w ≤ 1 and the original variance is H.
-/

noncomputable section
namespace Six.CrossWeak

open Letters.Channel Real Finset Frames FrameCov FrameBridge Comparison WeakNoise
open scoped Classical RealInnerProductSpace

private theorem inflate {H w P : ℝ} (hH : 0 < H) (hw : 0 ≤ w) (hw' : w ≤ 1)
    (hP : 0 ≤ P) :
    log (H*(1+w)) + P/(H*(1+w)) - 1 + w*P/(2*H) ≤ log H + P/H - 1 + w := by
  have ha : 0 < 1+w := by positivity
  have hlog := log_le_sub_one_of_pos ha
  have hdiv : P/(H*(1+w)) + w*P/(2*H) ≤ P/H := by
    field_simp
    nlinarith only [mul_nonneg (mul_nonneg hw hP) (sub_nonneg.mpr hw')]
  rw [log_mul hH.ne' ha.ne']
  linarith only [hdiv, hlog]

variable {n : ℕ} (x y : Word n) {ι : Type*} [Fintype ι]
    (e : OrthonormalBasis ι ℝ (Space n)) {g a H : ℝ}

/-- The weighted second moment includes the independent interference and noise. -/
theorem weighted_output (r w : ι → ℝ) (hg : 0 < g) (ha : a^2 = g)
    (hr : ∀ i, 0 < r i) (hH : 0 < H)
    (hw : ∀ i, 0 ≤ w i) (hw' : ∀ i, w i ≤ 1)
    (hs : ∀ i, w i ≠ 0 → r i = H) :
    (∑ i, w i * (axisPower x (e i) + g * axisPower y (e i) + g)) ≤
      2 * H * (FrameOutput.divergence x y e g a r + ∑ i, w i) := by
  let R' := fun i => r i * (1+w i)
  let P := fun i => axisPower x (e i) + g * axisPower y (e i) + g
  have hR : ∀ i, 0 < R' i := fun i => mul_pos (hr i) (by linarith only [hw i])
  have hd := FrameOutput.divergence_nonneg x y e hg a R' hR
  rw [FrameOutput.divergence_eq x y e hg ha] at hd ⊢
  have hsum : (∑ i, (log (R' i) + P i / R' i - 1)) + (∑ i, w i * P i) / (2 * H) ≤
      (∑ i, (log (r i) + P i / r i - 1)) + ∑ i, w i := by
    rw [sum_div, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    have hp : 0 ≤ P i := add_nonneg
      (add_nonneg (x.cov_nonneg _) (mul_nonneg hg.le (y.cov_nonneg _))) hg.le
    by_cases hz : w i = 0
    · simp [R', hz]
    · unfold R'
      rw [hs i hz]
      exact inflate hH (hw i) (hw' i) hp
  rw [mul_comm (2 * H), ← div_le_iff₀ (by positivity : 0 < 2 * H)]
  unfold P at hsum
  linarith only [hsum, hd]

variable (k : Constants) (v : Reference)
    (d : Planes.Decomposition (low x v.g) (low y v.g))
    (j : Bool) (a : ℝ) {δ : ℝ}

local notation "S" => weakSet x y k v d j
local notation "E" => axes x y k v d j
local notation "V" => (v.s+v.g+v.t)

/-- Any diagonal contraction on the weak block, in either sender's own frame. -/
theorem weighted_weak (w : d.Index → ℝ) (hv : Valid v δ) (ha : a^2 = v.g)
    (hw : ∀ i, 0 ≤ w i) (hw' : ∀ i, w i ≤ 1) :
    (∑ i ∈ S, w i * axisPower (own x y j) (E i)) ≤
      2 * V * (D x y k v d j a + ∑ i ∈ S, w i) := by
  have hr : ∀ i, 0 < R x y k v d j i := by
    intro i
    unfold R
    dsimp only
    split <;> exact FrameOutput.reference_pos v hv _ _
  have h := weighted_output (own x y j) (other x y j) E (R x y k v d j)
    (fun i => if i ∈ S then w i else 0) hv.hg ha hr
    ((FrameOutput.reference_pos v hv false true).trans_eq (hvalue v hv.hg))
    (by intro i; split; exact hw i; exact le_rfl)
    (by intro i; split; exact hw' i; exact zero_le_one)
    (by
      intro i hi
      apply constant x y k v d j hv.hg
      by_contra hn
      simp [hn] at hi)
  rw [divergence] at h
  simp only [ite_mul, zero_mul, ← sum_filter, filter_mem_eq_inter, univ_inter] at h
  refine le_trans (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hw i)) h
  exact (le_add_of_nonneg_right (mul_nonneg hv.hg.le ((other x y j).cov_nonneg _))).trans
    (le_add_of_nonneg_right hv.hg.le)

end Six.CrossWeak
