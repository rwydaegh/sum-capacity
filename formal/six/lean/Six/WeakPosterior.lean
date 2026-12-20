import Letters.InformationDerivative
import Letters.Posterior

/-! The two inputs are independent before observation. At each observation,
the only interaction in the log posterior is the negative inner product
of their contributions. Restricting to the two prior supports allows
zero masses in either alphabet. -/

noncomputable section

namespace Six.WeakSync

open Letters Letters.Entropy Letters.InformationDerivative Letters.ShiftLaw
open scoped RealInnerProductSpace

variable {ι κ E : Type} [Fintype ι] [Fintype κ] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E]

private abbrev Support (p : Law ι) := {i : ι // 0 < p.prob i}

private theorem support_nonempty (p : Law ι) : Nonempty (Support p) := by
  by_contra hn
  have hu (i : ι) : p.prob i ≤ 0 := le_of_not_gt fun hi => hn ⟨⟨i, hi⟩⟩
  have hz := Finset.sum_nonpos (s := Finset.univ) (fun i _ => hu i)
  rw [p.total] at hz
  exact one_pos.not_ge hz

private theorem support_sum {F : Type} [AddCommMonoid F] (p : Law ι) (f : ι → F)
    (h : ∀ i, p.prob i = 0 → f i = 0) : (∑ i : Support p, f i.val) = ∑ i, f i := by
  have hs := Fintype.sum_subtype_add_sum_subtype (fun i => 0 < p.prob i) f
  have hz : (∑ i : {i // ¬0 < p.prob i}, f i.val) = 0 :=
    Finset.sum_eq_zero fun i _ => h _ (le_antisymm (le_of_not_gt i.property) (p.nonneg _))
  rwa [hz, add_zero] at hs

private theorem support_sum₂ {F : Type} [AddCommMonoid F] (p : Law ι) (q : Law κ)
    (f : ι → κ → F) (h : ∀ i j, p.prob i = 0 ∨ q.prob j = 0 → f i j = 0) :
    (∑ i : Support p, ∑ j : Support q, f i.val j.val) = ∑ ij : ι × κ, f ij.1 ij.2 := by
  rw [Fintype.sum_prod_type]
  calc
    _ = ∑ i : Support p, ∑ j, f i.val j := Finset.sum_congr rfl fun i _ =>
      support_sum q (f i.val) fun j hj => h _ _ (.inr hj)
    _ = _ := support_sum p (fun i => ∑ j, f i j) fun i hi =>
      Finset.sum_eq_zero fun j _ => h _ _ (.inl hi)

private theorem independent_mean (w : ι → κ → ℝ) (x : ι → E) (z : κ → E) :
    Posterior.avg (Posterior.independent w) (fun i j => ⟪x i, z j⟫) =
      ⟪∑ i, ∑ j, w i j • x i, ∑ i, ∑ j, w i j • z j⟫ := by
  have hx : (∑ i, ∑ j, w i j • x i) = ∑ i, Posterior.row w i • x i := by
    simp only [Posterior.row, Finset.sum_smul]
  have hz : (∑ i, ∑ j, w i j • z j) = ∑ j, Posterior.col w j • z j := by
    simp only [Posterior.col, Finset.sum_smul]
    exact Finset.sum_comm
  rw [hx, hz, sum_inner]
  unfold Posterior.avg Posterior.independent
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_smul_left, inner_sum, Finset.mul_sum]
  simp only [real_inner_smul_right, mul_assoc]

private def gaussianMass (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] : ℝ :=
  (Real.pi / (2 : ℝ)⁻¹) ^ ((Module.finrank ℝ E : ℝ) / 2)

/-- The posterior interaction has coefficient one, since the observation
noise has unit variance. -/
theorem swap (p : Law ι) (q : Law κ) (x : ι → E) (z : κ → E) (y : E) :
    let r := mix p q
    let u := fun ij : ι × κ => x ij.1 + z ij.2
    (∑ ij, post r u y ij * ⟪x ij.1, z ij.2⟫) ≤
      ⟪mean r u y (fun ij => x ij.1), mean r u y (fun ij => z ij.2)⟫ := by
  intro r u
  let := support_nonempty p
  let := support_nonempty q
  let w (i : Support p) (j : Support q) := post r u y (i.val, j.val)
  let X (i : Support p) := x i.val
  let Z (j : Support q) := z j.val
  have hw (i : ι) (j : κ) : post r u y (i, j) =
      p.prob i * q.prob j / gaussianMass E *
        Real.exp ((-(2 * 1 : ℝ)⁻¹) * ‖y - (x i + z j)‖ ^ 2) / pdf r u y := rfl
  have hzero (i : ι) (j : κ) (h : p.prob i = 0 ∨ q.prob j = 0) :
      post r u y (i, j) = 0 := by
    rcases h with h | h <;> simp [hw, h]
  have ht : ∑ i, ∑ j, w i j = 1 :=
    (support_sum₂ p q (fun i j => post r u y (i, j)) hzero).trans (post_sum r u y)
  have hm : 0 < gaussianMass E := Real.rpow_pos_of_pos (div_pos Real.pi_pos (by norm_num)) _
  have hd := pdf_pos r u y
  have hp (i : Support p) (j : Support q) : 0 < w i j := by
    unfold w
    rw [hw]
    exact div_pos (mul_pos (div_pos (mul_pos i.property j.property) hm) (Real.exp_pos _)) hd
  let f (i : Support p) := Real.log (p.prob i.val) - Real.log (gaussianMass E) -
    Real.log (pdf r u y) - ‖y - X i‖ ^ 2 / 2
  let h (j : Support q) := Real.log (q.prob j.val) + ⟪y, Z j⟫ - ‖Z j‖ ^ 2 / 2
  have hl (i : Support p) (j : Support q) :
      Real.log (w i j) = f i + h j - 1 * ⟪X i, Z j⟫ := by
    have hij := mul_pos i.property j.property
    have hij' := div_pos hij hm
    unfold w f h X Z
    rw [hw, Real.log_div (mul_pos hij' (Real.exp_pos _)).ne' hd.ne',
      Real.log_mul hij'.ne' (Real.exp_pos _).ne', Real.log_div hij.ne' hm.ne',
      Real.log_mul i.property.ne' j.property.ne', Real.log_exp,
      show y - (x i.val + z j.val) = y - x i.val - z j.val by abel,
      norm_sub_sq_real, inner_sub_left]
    ring
  have ha := Posterior.avg_le_independent (c := fun i j => ⟪X i, Z j⟫)
    (f := f) (h := h) (r := 1) hp ht hl zero_le_one
  rw [independent_mean] at ha
  have hc : Posterior.avg w (fun i j => ⟪X i, Z j⟫) =
      ∑ ij, post r u y ij * ⟪x ij.1, z ij.2⟫ :=
    support_sum₂ p q (fun i j => post r u y (i, j) * ⟪x i, z j⟫)
      fun i j e => by rw [hzero i j e, zero_mul]
  have hx : (∑ i, ∑ j, w i j • X i) = mean r u y (fun ij => x ij.1) :=
    support_sum₂ p q (fun i j => post r u y (i, j) • x i)
      fun i j e => by rw [hzero i j e, zero_smul]
  have hz : (∑ i, ∑ j, w i j • Z j) = mean r u y (fun ij => z ij.2) :=
    support_sum₂ p q (fun i j => post r u y (i, j) • z j)
      fun i j e => by rw [hzero i j e, zero_smul]
  rwa [hc, hx, hz] at ha

end Six.WeakSync
