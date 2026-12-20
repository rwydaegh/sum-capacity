import Letters.ShiftLaw

/-! The contribution of a centered tail to the shift derivative.
A second independent draw replaces centering by a difference of densities. -/
noncomputable section
namespace Letters.ShiftLaw

open MeasureTheory Entropy Finset
open scoped RealInnerProductSpace

variable {ι E F : Type*} [NormedAddCommGroup F]

/-- The part discarded by truncation to the closed ball of radius R. -/
def tailResidual (R : ℝ) (x : ι → F) (i : ι) := if R < ‖x i‖ then x i else 0

private def tailCost (R : ℝ) (v : F) := if R < ‖v‖ then 1 + ‖v‖^4 else 0

private theorem tailCost_nonneg (R : ℝ) (v : F) : 0 ≤ tailCost R v := by
  unfold tailCost
  split <;> positivity

private theorem tail_pair_cost (R : ℝ) (x : ι → F) (i j : ι) :
    ‖tailResidual R x i‖^2 * ‖x i - x j‖^2 ≤
      4 * (tailCost R (x i) + tailCost R (x j)) := by
  have hi := tailCost_nonneg R (x i)
  have hj := tailCost_nonneg R (x j)
  by_cases h : R < ‖x i‖
  · rw [tailResidual, ite_eq_left h]
    rcases le_total ‖x j‖ ‖x i‖ with hji | hij
    · have hnorm : ‖x i - x j‖ ≤ 2 * ‖x i‖ :=
        (norm_sub_le _ _).trans (by linarith)
      refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hnorm 2)
        (sq_nonneg ‖x i‖)).trans ?_
      rw [show tailCost R (x i) = 1 + ‖x i‖^4 by exact ite_eq_left h]
      linarith
    · have hnorm : ‖x i - x j‖ ≤ 2 * ‖x j‖ :=
        (norm_sub_le _ _).trans (by linarith)
      refine (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hij 2)
        (pow_le_pow_left₀ (norm_nonneg _) hnorm 2) (sq_nonneg _) (sq_nonneg _)).trans ?_
      rw [show tailCost R (x j) = 1 + ‖x j‖^4 by exact ite_eq_left (h.trans_le hij)]
      linarith
  · rw [tailResidual, ite_eq_right h, norm_zero, zero_pow (by decide : 2 ≠ 0), zero_mul]
    positivity

variable [Fintype ι]

private theorem tail_factor (p : Law ι) (f g : ι → ℝ) :
    (∑ k, (mix p p).prob k * (f k.1 * g k.2)) =
      (∑ i, p.prob i * f i) * (∑ j, p.prob j * g j) := by
  rw [Fintype.sum_prod_type, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun j _ => by simp only [mix]; ring

private theorem tail_sum (p : Law ι) (f : ι → ℝ) (c : ℝ) :
    (∑ k, (mix p p).prob k * (c * (f k.1 + f k.2))) =
      2 * c * (∑ i, p.prob i * f i) := by
  have hl := tail_factor p f (fun _ => 1)
  have hr := tail_factor p (fun _ => 1) f
  simp only [mul_one, one_mul, p.total] at hl hr
  simp only [mul_left_comm ((mix p p).prob _) c, ← mul_sum, mul_add, sum_add_distrib, hl, hr]
  ring

variable [InnerProductSpace ℝ F]

private theorem tail_dot (p : Law ι) (r : ι → E → ℝ) (d : ι → F) (H : E → F) (y : E) :
    dot p r (center p d) H y =
      ∑ k, (mix p p).prob k * ((r k.1 y - r k.2 y) * ⟪H y, d k.1⟫) := by
  have hl := tail_factor p (fun i => r i y * ⟪H y, d i⟫) (fun _ => 1)
  have hr := tail_factor p (fun i => ⟪H y, d i⟫) (fun j => r j y)
  simp only [mul_one, p.total] at hl
  simp only [dot, center, inner_sub_right, inner_sum, real_inner_smul_right,
    sub_mul, mul_sub, sum_sub_distrib, mul_comm (r _ y) (⟪H y, d _⟫), mul_assoc]
  simp only [mul_comm (r _ y) (⟪H y, d _⟫)] at hl
  rw [hl, hr, mul_comm (∑ i, p.prob i * ⟪H y, d i⟫), sum_mul]
  simp only [mul_assoc]

private theorem tail_young {s t c : ℝ} (hs : 0 < s) (ht : 0 < t) (hc : 0 < c)
    (u v : F) :
    2 * c * ((s - t) * ⟪u, v⟫) ≤ ‖v‖^2 * (Real.sqrt s - Real.sqrt t)^2 +
      2 * c^2 * ‖u‖^2 * (s + t) := by
  have hdiff : s - t = (Real.sqrt s - Real.sqrt t) * (Real.sqrt s + Real.sqrt t) := by
    rw [mul_comm (Real.sqrt s - Real.sqrt t), ← sq_sub_sq, Real.sq_sqrt hs.le, Real.sq_sqrt ht.le]
  have hsum : (Real.sqrt s + Real.sqrt t)^2 ≤ 2 * (s + t) := by
    linarith [Real.sq_sqrt hs.le, Real.sq_sqrt ht.le, sq_nonneg (Real.sqrt s - Real.sqrt t)]
  calc
    _ ≤ 2 * c * (|s - t| * (‖u‖ * ‖v‖)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (abs_nonneg _)
    _ = 2 * (‖v‖ * |Real.sqrt s - Real.sqrt t|) *
        (c * ‖u‖ * (Real.sqrt s + Real.sqrt t)) := by
      rw [hdiff, abs_mul, abs_of_nonneg (show 0 ≤ Real.sqrt s + Real.sqrt t by positivity)]
      ring
    _ ≤ (‖v‖ * |Real.sqrt s - Real.sqrt t|)^2 +
        (c * ‖u‖ * (Real.sqrt s + Real.sqrt t))^2 := by
      linarith only [sq_nonneg (‖v‖ * |Real.sqrt s - Real.sqrt t| -
        c * ‖u‖ * (Real.sqrt s + Real.sqrt t))]
    _ ≤ _ := by
      rw [mul_pow, sq_abs, mul_pow]
      exact add_le_add le_rfl ((mul_le_mul_of_nonneg_left hsum (sq_nonneg _)).trans_eq
        (by ring))

private theorem tail_pointwise (p : Law ι) (r : ι → E → ℝ) (d : ι → F) (H : E → F)
    {c : ℝ} (hc : 0 < c) (hr : ∀ i y, 0 < r i y) (y : E) :
    2 * c * dot p r (center p d) H y ≤
      (∑ k, (mix p p).prob k * (‖d k.1‖^2 *
        (Real.sqrt (r k.1 y) - Real.sqrt (r k.2 y))^2)) +
      4 * c^2 * (avg p r y * ‖H y‖^2) := by
  rw [tail_dot, mul_sum]
  have hy := sum_le_sum (s := univ) fun k _ => mul_le_mul_of_nonneg_left
    (tail_young (hr k.1 y) (hr k.2 y) hc (H y) (d k.1)) ((mix p p).nonneg k)
  simp only [mul_add ((mix p p).prob _), sum_add_distrib] at hy
  rw [tail_sum p (fun i => r i y) (2 * c^2 * ‖H y‖^2)] at hy
  simp only [mul_left_comm (2 * c) ((mix p p).prob _)]
  refine hy.trans_eq ?_
  unfold avg
  ring

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

omit [InnerProductSpace ℝ F] in
/-- A fourth-moment tail bound controls the pairwise Hellinger term. -/
private theorem tail_integral (p : Law ι) (x : ι → F) (r : ι → E → ℝ)
    {R A b e : ℝ} (hA : 0 ≤ A)
    (htail : (∑ i, p.prob i * tailCost R (x i)) ≤ e)
    (hint : ∀ i j, Integrable (fun y => (Real.sqrt (r i y) - Real.sqrt (r j y))^2))
    (hhell : ∀ i j, (∫ y, (Real.sqrt (r i y) - Real.sqrt (r j y))^2) ≤
      b^2 * ‖x i - x j‖^2 * A / 4) :
    let S := fun y => ∑ k, (mix p p).prob k * (‖tailResidual R x k.1‖^2 *
      (Real.sqrt (r k.1 y) - Real.sqrt (r k.2 y))^2)
    Integrable S ∧ (∫ y, S y) ≤ 2 * (b^2 * A) * e := by
  have hi (k : ι × ι) (_ : k ∈ univ) :=
    ((hint k.1 k.2).const_mul (‖tailResidual R x k.1‖^2)).const_mul ((mix p p).prob k)
  refine ⟨integrable_finsetSum univ hi, ?_⟩
  dsimp only
  rw [integral_finsetSum univ hi]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left htail
    (show 0 ≤ 2 * (b^2 * A) by positivity))
  rw [← tail_sum p (fun i => tailCost R (x i)) (b^2 * A)]
  refine sum_le_sum fun k _ => ?_
  rw [integral_const_mul, integral_const_mul]
  apply mul_le_mul_of_nonneg_left _ ((mix p p).nonneg k)
  calc
    _ ≤ ‖tailResidual R x k.1‖^2 * (b^2 * ‖x k.1 - x k.2‖^2 * A / 4) :=
      mul_le_mul_of_nonneg_left (hhell _ _) (sq_nonneg _)
    _ = b^2 * A / 4 * (‖tailResidual R x k.1‖^2 * ‖x k.1 - x k.2‖^2) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left (tail_pair_cost R x k.1 k.2)
      (show 0 ≤ b^2 * A / 4 by positivity)).trans_eq (by ring)

/-- Bound the contribution of the centered tail using the squared Hellinger
distance between rows and a second moment of the test under their average. -/
theorem dot_center_tail_le (p : Law ι) (x : ι → F) (r : ι → E → ℝ) (H : E → F)
    {R A b e : ℝ} (hb : 0 < b) (he : 0 < e) (hr : ∀ i y, 0 < r i y)
    (htail : (∑ i, p.prob i * (if R < ‖x i‖ then 1 + ‖x i‖^4 else 0)) ≤ e)
    (hint : ∀ i j, Integrable (fun y => (Real.sqrt (r i y) - Real.sqrt (r j y))^2))
    (hhell : ∀ i j, (∫ y, (Real.sqrt (r i y) - Real.sqrt (r j y))^2) ≤
      b^2 * ‖x i - x j‖^2 * A / 4)
    (hH : Integrable (fun y => avg p r y * ‖H y‖^2))
    (hA : (∫ y, avg p r y * ‖H y‖^2) ≤ A) :
    (∫ y, dot p r (center p (tailResidual R x)) H y) ≤ b * A * (3 * Real.sqrt e) := by
  have hA₀ : 0 ≤ A := by
    refine le_trans (integral_nonneg ?_) hA
    intro y
    exact mul_nonneg (sum_nonneg fun i _ => mul_nonneg (p.nonneg i) (hr i y).le)
      (sq_nonneg _)
  by_cases hd : Integrable (dot p r (center p (tailResidual R x)) H)
  · let c := b * Real.sqrt e
    have hc : 0 < c := by unfold c; positivity
    obtain ⟨hi, hu⟩ := tail_integral p x r (R := R) hA₀ htail hint hhell
    have h := integral_mono (hd.const_mul (2 * c)) (hi.add (hH.const_mul (4 * c^2)))
      (tail_pointwise p r (tailResidual R x) H hc hr)
    simp only [Pi.add_apply] at h
    rw [integral_add hi (hH.const_mul _), integral_const_mul, integral_const_mul] at h
    apply le_of_mul_le_mul_left _ (show 0 < 2 * c by positivity)
    refine h.trans ((add_le_add hu (mul_le_mul_of_nonneg_left hA
      (show 0 ≤ 4 * c^2 by positivity))).trans_eq ?_)
    unfold c
    rw [mul_pow, Real.sq_sqrt he.le]
    ring_nf
    rw [Real.sq_sqrt he.le]
  · rw [integral_undef hd]
    positivity

end Letters.ShiftLaw
