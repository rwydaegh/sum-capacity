import Six.WeakPosterior

/-! The score square for a pair of finite inputs. The algebra is for any
posterior and any block of coordinates. Only the last inequality uses the
sign of the posterior cross-covariance in the whole space. -/

noncomputable section

namespace Six.WeakSync

open Letters Letters.Entropy Letters.InformationDerivative Letters.ShiftLaw
open MeasureTheory Finset
open scoped RealInnerProductSpace

variable {ι κ E : Type} [Fintype ι] [Fintype κ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- After adding the cross term the quadratic expression is affine in
the two input values. This permits evaluation at their posterior means. -/
private theorem affine_square (v m x z : E) (d e : ℝ) :
    ‖v - (d • x + e • z)‖ ^ 2 - ⟪x + z - m, d^2 • x + e^2 • z⟫ +
      (e-d)^2 * ⟪x, z⟫ =
    ‖v‖^2 + ⟪x, d^2 • m - (2*d) • v⟫ + ⟪z, e^2 • m - (2*e) • v⟫ := by
  simp only [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right,
    inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm x v, real_inner_comm z v, real_inner_comm x m, real_inner_comm z m,
    real_inner_comm x z]
  ring

/-- Blockwise completion of the square. No sign is needed on the
cross-covariance, which can have either sign for an individual block. -/
theorem square_average (w : ι → ℝ) (hw : ∑ i, w i = 1) (x z : ι → E) (v : E)
    (d e : ℝ) :
    let M := ∑ i, w i • x i
    let J := ∑ i, w i • z i
    (∑ i, w i * ‖v - (d • x i + e • z i)‖^2) -
      (∑ i, w i * ⟪x i + z i - (M+J), d^2 • x i + e^2 • z i⟫) +
      (e-d)^2 * (∑ i, w i * ⟪x i, z i⟫) =
    ‖v - (d • M + e • J)‖^2 + (e-d)^2 * ⟪M,J⟫ := by
  intro M J
  have hh := affine_square v (M+J) M J d e
  rw [sub_self, inner_zero_left, sub_zero] at hh
  rw [hh]
  have hx (a : E) : ⟪M,a⟫ = ∑ i, w i * ⟪x i,a⟫ := by
    simp only [M, sum_inner, real_inner_smul_left]
  have hz (a : E) : ⟪J,a⟫ = ∑ i, w i * ⟪z i,a⟫ := by
    simp only [J, sum_inner, real_inner_smul_left]
  calc
    _ = ∑ i, w i * (‖v - (d • x i + e • z i)‖^2 -
        ⟪x i + z i - (M+J), d^2 • x i + e^2 • z i⟫ +
        (e-d)^2 * ⟪x i,z i⟫) := by
      rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => by ring
    _ = _ := by
      simp only [affine_square, mul_add, sum_add_distrib, ← sum_mul, hw, one_mul, hx, hz]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Reflection through the center of a Gaussian atom gives the exact
second moment and integrability of its affine displacement. -/
theorem atom_square (p : Law ι) (u : ι → E) (i : ι) (z : E) (c : ℝ) :
    Integrable (fun y => atom p u i y * ‖c • (y - u i) - z‖^2) ∧
    (∫ y, atom p u i y * ‖c • (y - u i) - z‖^2) =
      c^2 * (p.prob i * (Module.finrank ℝ E : ℝ)) + p.prob i * ‖z‖^2 := by
  let f := fun y => atom p u i y * ‖c • (y - u i) - z‖^2
  let a := u i + u i
  have he (y : E) : f y + f (a - y) =
      2 * (c^2 * (atom p u i y * ‖y - u i‖^2) + atom p u i y * ‖z‖^2) := by
    have hr : a - y - u i = -(y - u i) := by unfold a; abel
    have ha : atom p u i (a - y) = atom p u i y := by
      unfold atom Score.component
      rw [hr, norm_neg]
    unfold f
    rw [ha, hr, smul_neg, neg_sub_left, norm_neg, ← mul_add, add_comm (_ ^ 2), add_comm z (c • _),
      parallelogram_law_with_norm ℝ, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  have ha := integrable_atom p u i
  have hb := integrable_atom_second p u i
  have hi : Integrable f := by
    refine (((hb.const_mul (c^2)).add (ha.mul_const (‖z‖^2))).const_mul 2).mono'
      (ha.aestronglyMeasurable.mul (by fun_prop)) ?_
    filter_upwards with y
    simp only [Pi.add_apply, ← he]
    rw [Real.norm_of_nonneg (show 0 ≤ f y from
      mul_nonneg (atom_nonneg _ _ _ _) (sq_nonneg _))]
    exact le_add_of_nonneg_right (mul_nonneg (atom_nonneg _ _ _ _) (sq_nonneg _))
  refine ⟨hi, ?_⟩
  have hu := integral_congr_ae (μ := volume) (ae_of_all _ he)
  rw [integral_add hi (hi.comp_sub_left a), integral_sub_left_eq_self f volume a,
    integral_const_mul, integral_add (hb.const_mul _) (ha.mul_const _),
    integral_const_mul, integral_mul_const, integral_atom, integral_atom_second] at hu
  change (∫ y, f y) = _
  linarith only [hu]

/-- For any velocity the entropy derivative has an integrable density.
Use the affine curve of centers with this velocity at the origin. -/
theorem integrable_velocity (p : Law ι) (u h : ι → E) :
    Integrable (fun y => pdf p u y *
      ∑ i, post p u y i * ⟪u i - mean p u y u, h i⟫) := by
  have hd : HasDerivAt (fun t : ℝ => t • h + u) h 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const h).add_const u
  simpa only [zero_smul, zero_add, sub_zero] using
    (entropy_derivative p hd (fun _ => 0)).1

/-- An upper bound for the entropy derivative under a posterior
cross-moment comparison, before using independence of the inputs. -/
theorem square_of_swap (r : Law ι) (x z : ι → E) (c : ℝ)
    (hswap : let u := fun i => x i + z i
      ∀ y, (∑ i, post r u y i * ⟪x i, z i⟫) ≤ ⟪mean r u y x, mean r u y z⟫) :
    let u := fun i => x i + z i
    let h := fun i => c^2 • x i + (1+c)^2 • z i
    (∫ y, pdf r u y * ∑ i, post r u y i * ⟪u i - mean r u y u, h i⟫) ≤
      c^2 * (Module.finrank ℝ E : ℝ) + ∑ i, r.prob i * ‖z i‖^2 := by
  intro u h
  let f := fun i y => atom r u i y * ‖c • (y - u i) - z i‖^2
  have hi (i : ι) : Integrable (f i) := (atom_square r u i (z i) c).1
  have hs (y : E) :
      pdf r u y * (∑ i, post r u y i * ⟪u i - mean r u y u, h i⟫) ≤ ∑ i, f i y := by
    have hm : mean r u y u = mean r u y x + mean r u y z := by
      simp only [mean, u, smul_add, sum_add_distrib]
    have he (i : ι) :
        c • y - (c • x i + (1+c) • z i) = c • (y - u i) - z i := by
      simp only [u, add_smul, one_smul, smul_sub, smul_add]
      abel
    have hh := square_average (post r u y) (post_sum r u y) x z (c • y) c (1+c)
    change (∑ i, post r u y i * ‖c • y - (c • x i + (1+c) • z i)‖^2) -
      (∑ i, post r u y i * ⟪u i - (mean r u y x + mean r u y z), h i⟫) +
      (1+c-c)^2 * (∑ i, post r u y i * ⟪x i, z i⟫) =
      ‖c • y - (c • mean r u y x + (1+c) • mean r u y z)‖^2 +
      (1+c-c)^2 * ⟪mean r u y x, mean r u y z⟫ at hh
    simp only [he, ← hm, add_sub_cancel_right, one_pow, one_mul] at hh
    have hb : (∑ i, post r u y i * ⟪u i - mean r u y u, h i⟫) ≤
        ∑ i, post r u y i * ‖c • (y - u i) - z i‖^2 := by
      linarith only [hh, hswap y, sq_nonneg ‖c • y -
        (c • mean r u y x + (1+c) • mean r u y z)‖]
    refine (mul_le_mul_of_nonneg_left hb (pdf_pos _ _ _).le).trans_eq ?_
    simp only [mul_sum, ← mul_assoc, pdf_post, f]
  refine (integral_mono (integrable_velocity r u h)
    (integrable_finsetSum _ fun i _ => hi i) hs).trans_eq ?_
  rw [integral_finsetSum _ fun i _ => hi i]
  have hf (i : ι) : (∫ y, f i y) =
      c^2 * (r.prob i * (Module.finrank ℝ E : ℝ)) + r.prob i * ‖z i‖^2 :=
    (atom_square r u i (z i) c).2
  simp only [hf, sum_add_distrib, ← mul_sum, ← sum_mul, r.total, one_mul]

/-- For independent inputs the full posterior cross-covariance is
nonpositive. Integrating the square gives a bound for the entropy
derivative in terms of just the dimension and the second input energy. -/
theorem square (p : Law ι) (q : Law κ) (x : ι → E) (z : κ → E) (c : ℝ) :
    let r := mix p q
    let u := fun ij : ι × κ => x ij.1 + z ij.2
    let h := fun ij : ι × κ => c^2 • x ij.1 + (1+c)^2 • z ij.2
    (∫ y, pdf r u y * ∑ ij, post r u y ij * ⟪u ij - mean r u y u, h ij⟫) ≤
      c^2 * (Module.finrank ℝ E : ℝ) + ∑ j, q.prob j * ‖z j‖^2 := by
  intro r u h
  refine (square_of_swap r (fun ij => x ij.1) (fun ij => z ij.2) c
    (swap p q x z)).trans_eq ?_
  simp only [r, mix, Fintype.sum_prod_type, mul_assoc, ← mul_sum, ← sum_mul,
    p.total, one_mul]

end Six.WeakSync
