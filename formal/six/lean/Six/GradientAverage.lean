import Six.Gradient

/-!
# Weighted gradient estimate for finite Gaussian families

Apply the Gaussian inequality to the average of a family of functions.
The variance within each fiber accounts for the loss in their averaged
second moment. Coordinatewise Jensen bounds the resulting gradient energy.
-/

noncomputable section
namespace Six.Gradient

open Letters.Entropy MeasureTheory ProbabilityTheory Real
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {κ ι : Type*} [Fintype κ] [Fintype ι]
    {f : E → ℝ} {G : E → E} {C : ℝ}

local notation "γ" => stdGaussian E

/-- Each coordinate retains the full linear energy. The remaining variance
pays twice the smallest weight. -/
theorem weighted (b : OrthonormalBasis κ ℝ E) (ν : κ → ℝ) (m : ℝ)
    (hm : 0 ≤ m) (hν : ∀ j, m ≤ ν j)
    (hf : MemLp f 2 γ) (h0 : (∫ x, f x ∂γ) = 0)
    (hd : ∀ x, HasGradientAt f (G x) x) (hG : Measurable G) (hb : ∀ x, ‖G x‖ ≤ C) :
    (∑ j, ν j * ⟪b j,linear f⟫ ^ 2) +
      2 * m * ((∫ x, f x ^ 2 ∂γ) - ‖linear f‖ ^ 2) ≤
      ∑ j, ν j * ∫ z, ⟪b j,G z⟫ ^ 2 ∂γ := by
  let A := fun j => ⟪b j,linear f⟫ ^ 2
  let D := fun j => ∫ z, ⟪b j,G z⟫ ^ 2 ∂γ
  have hi (j) : MemLp (fun z => ⟪b j,G z⟫) 2 γ := (gradient_mem hG hb).const_inner (b j)
  have hv (j) : A j ≤ D j := by
    have h := variance_nonneg (fun z => ⟪b j,G z⟫) γ
    rw [variance_eq_sub (hi j), stein hf h0 hd hG hb (b j)] at h
    exact sub_nonneg.mp h
  have ha : (∑ j, A j) = ‖linear f‖ ^ 2 := b.sum_sq_inner_right _
  have hD : (∑ j, D j) = ∫ z, ‖G z‖ ^ 2 ∂γ := by
    unfold D
    rw [← integral_finsetSum _ (fun j _ => (hi j).integrable_sq)]
    simp only [b.sum_sq_inner_right]
  have hx : (∑ j, (ν j * A j + m * (D j - A j))) ≤ ∑ j, ν j * D j := by
    refine Finset.sum_le_sum fun j _ => ?_
    linarith only [mul_nonneg (sub_nonneg.mpr (hν j)) (sub_nonneg.mpr (hv j))]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hD, ha] at hx
  change (∑ j, ν j * A j) + _ ≤ ∑ j, ν j * D j
  linarith only [hx, mul_le_mul_of_nonneg_left (poincare hf h0 hd hG hb) hm]

omit [BorelSpace E] in
private theorem average_variance (p : Law ι) (f : ι → E → ℝ)
    (hf : ∀ a, MemLp (f a) 2 γ) :
    let u := fun z => ∑ i, p.prob i * f i z
    MemLp u 2 γ ∧
    (∫ z, u z ^ 2 ∂γ) = (∑ a, p.prob a * ∫ z, f a z ^ 2 ∂γ) -
      ∑ a, p.prob a * ∫ z, (f a z - u z) ^ 2 ∂γ := by
  intro u
  have hu : MemLp u 2 γ := memLp_finsetSum Finset.univ fun i _ => (hf i).const_mul _
  refine ⟨hu, ?_⟩
  have h (z : E) : u z ^ 2 = (∑ a, p.prob a * f a z ^ 2) -
      ∑ a, p.prob a * (f a z - u z) ^ 2 := by
    have he (a : ι) : p.prob a * (f a z - u z) ^ 2 =
        p.prob a * f a z ^ 2 - 2 * p.prob a * f a z * u z + p.prob a * u z ^ 2 := by ring
    simp_rw [he, mul_assoc 2 (p.prob _) (f _ z)]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
      ← Finset.sum_mul, p.total]
    unfold u
    ring
  have hi (a : ι) := (hf a).integrable_sq.const_mul (p.prob a)
  have hj (a : ι) : Integrable (fun z => p.prob a * (f a z - u z) ^ 2) γ :=
    ((hf a).sub hu).integrable_sq.const_mul (p.prob a)
  simp_rw [h]
  rw [integral_sub (integrable_finsetSum _ (fun a _ => hi a))
    (integrable_finsetSum _ (fun a _ => hj a)), integral_finsetSum _ (fun a _ => hi a),
    integral_finsetSum _ (fun a _ => hj a)]
  simp only [integral_const_mul]

omit [BorelSpace E] in
private theorem average_sq_le (p : Law ι) (f : ι → E → ℝ)
    (hf : ∀ a, MemLp (f a) 2 γ) :
    (∫ z, (∑ a, p.prob a * f a z) ^ 2 ∂γ) ≤ ∑ a, p.prob a * ∫ z, f a z ^ 2 ∂γ := by
  rw [(average_variance p f hf).2]
  exact sub_le_self _ (Finset.sum_nonneg fun a _ =>
    mul_nonneg (p.nonneg a) (integral_nonneg fun _ => sq_nonneg _))

/-- For a centered family, average the functions first and retain the
linear moments of the average in the weighted Gaussian estimate. -/
theorem average (b : OrthonormalBasis κ ℝ E) (p : Law ι) (f : ι → E → ℝ)
    (G : ι → E → E) (ν : κ → ℝ) (m : ℝ) (hm : 0 ≤ m) (hν : ∀ j, m ≤ ν j)
    (hf : ∀ a, MemLp (f a) 2 γ) (h0 : (∑ a, p.prob a * ∫ z, f a z ∂γ) = 0)
    (hd : ∀ a x, HasGradientAt (f a) (G a x) x)
    (hG : ∀ a, Measurable (G a)) {C : ℝ} (hb : ∀ a x, ‖G a x‖ ≤ C) :
    let Λ := fun j => ∑ a, p.prob a * ∫ z, f a z * ⟪b j,z⟫ ∂γ
    let e := ∑ a, p.prob a * ∫ z, f a z ^ 2 ∂γ
    let η := ∑ a, p.prob a * ∫ z, (f a z - ∑ i, p.prob i * f i z) ^ 2 ∂γ
    (∑ j, ν j * Λ j ^ 2) + 2 * m * (e - η - ∑ j, Λ j ^ 2) ≤
      ∑ j, ν j * ∑ a, p.prob a * ∫ z, ⟪b j,G a z⟫ ^ 2 ∂γ := by
  intro Λ e η
  let u := fun z => ∑ i, p.prob i * f i z
  let D := fun z => ∑ i, p.prob i • G i z
  have hu : MemLp u 2 γ := (average_variance p f hf).1
  have he : (∫ z, u z ^ 2 ∂γ) = e - η := (average_variance p f hf).2
  have hu0 : (∫ z, u z ∂γ) = 0 := by
    unfold u
    rw [integral_finsetSum _ (fun i _ => ((hf i).integrable (by simp)).const_mul _)]
    simp_rw [integral_const_mul]
    exact h0
  have hd' (x : E) : HasGradientAt u (D x) x := by
    change HasFDerivAt u (innerSL ℝ (D x)) x
    unfold D u
    simp only [map_sum, map_smul]
    exact HasFDerivAt.fun_sum fun i _ => (hd i x).hasFDerivAt.const_mul _
  have hD : Measurable D :=
    Finset.measurable_sum _ fun i _ => (hG i).const_smul (p.prob i)
  have hb' (x : E) : ‖D x‖ ≤ C := by
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ i, p.prob i * C := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [norm_smul, Real.norm_of_nonneg (p.nonneg i)]
        exact mul_le_mul_of_nonneg_left (hb i x) (p.nonneg i)
      _ = C := by rw [← Finset.sum_mul, p.total, one_mul]
  have hl (j : κ) : ⟪b j,linear u⟫ = Λ j := by
    rw [← linear_inner hu]
    have hi : MemLp (fun z => ⟪b j,z⟫) 2 γ := IsGaussian.memLp_two_id.const_inner (b j)
    have hj (i : ι) : Integrable (fun z => p.prob i * (f i z * ⟪b j,z⟫)) γ :=
      ((hf i).integrable_mul hi).const_mul _
    unfold u Λ
    simp_rw [Finset.sum_mul, mul_assoc]
    rw [integral_finsetSum _ (fun i _ => hj i)]
    simp only [integral_const_mul]
  have hw := weighted b ν m hm hν hu hu0 hd' hD hb'
  rw [he, ← b.sum_sq_inner_right (linear u)] at hw
  simp_rw [hl] at hw
  refine hw.trans (Finset.sum_le_sum fun j _ => ?_)
  refine mul_le_mul_of_nonneg_left ?_ (hm.trans (hν j))
  simp only [D, inner_sum, real_inner_smul_right]
  exact average_sq_le p (fun a z => ⟪b j,G a z⟫)
    (fun a => (gradient_mem (hG a) (hb a)).const_inner (b j))

end Six.Gradient
