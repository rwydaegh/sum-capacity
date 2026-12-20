import Letters.ShiftLaw

/-! Comparing two families of probability densities that agree outside a
specified set of labels. A common density controls the changed rows. -/

noncomputable section
namespace Letters.ShiftLaw

open MeasureTheory Entropy Finset

variable {ι E : Type*} [Fintype ι]

private theorem change_avg_pos (p : Law ι) (r : ι → E → ℝ) (hr : ∀ i y, 0 < r i y)
    (y : E) : 0 < avg p r y := by
  have hex : ∃ i, 0 < p.prob i := by
    by_contra! h
    have hu := sum_nonpos (s := univ) (fun i _ => h i)
    rw [p.total] at hu
    exact one_pos.not_ge hu
  obtain ⟨i, hi⟩ := hex
  exact sum_pos' (fun j _ => mul_nonneg (p.nonneg j) (hr j y).le)
    ⟨i, mem_univ _, mul_pos hi (hr i y)⟩

private theorem change_log_tangent {x z : ℝ} (hx : 0 < x) (hz : 0 < z) :
    x * (Real.log z - Real.log x) ≤ z - x := by
  have h := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hz hx)) hx.le
  rwa [Real.log_div hz.ne' hx.ne', mul_sub x (z / x), mul_div_cancel₀ _ hx.ne', mul_one] at h

/-- Replacing the average density by an arbitrary positive test density costs
at most the difference of the densities, pointwise. -/
private theorem change_test (p : Law ι) (r : ι → E → ℝ) (hr : ∀ i y, 0 < r i y)
    (y : E) {m : ℝ} (hm : 0 < m) :
    kl p r y ≤ (∑ i, p.prob i * r i y * (Real.log (r i y) - Real.log m)) +
      (m - avg p r y) := by
  calc
    _ = (∑ i, p.prob i * r i y * (Real.log (r i y) - Real.log m)) +
        avg p r y * (Real.log m - Real.log (avg p r y)) := by
      unfold kl avg
      rw [sum_mul, ← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      ring
    _ ≤ _ := add_le_add le_rfl (change_log_tangent (change_avg_pos p r hr y) hm)

private def change_charge (p : Law ι) (r s : ι → E → ℝ) (bad : ι → Prop)
    [DecidablePred bad] (a : ι → ℝ) (c : ℝ) (i : ι) (y : E) :=
  if bad i then r i y * (a i - Real.log c) + (avg p s y - s i y) else 0

private theorem change_pointwise (p : Law ι) (r s : ι → E → ℝ) (bad : ι → Prop)
    [DecidablePred bad] (g : E → ℝ) (a : ι → ℝ) {c : ℝ} (hc : 0 < c)
    (hg : ∀ y, 0 < g y) (hr : ∀ i y, 0 < r i y) (hs : ∀ i y, 0 < s i y)
    (he : ∀ i, ¬bad i → r i = s i)
    (hcost : ∀ i, bad i → ∀ y, Real.log (r i y) ≤ Real.log (g y) + a i) (y : E) :
    kl p r y ≤ kl p s y + (avg p s y + c * g y - avg p r y) +
      ∑ i, p.prob i * change_charge p r s bad a c i y := by
  let m := avg p s y + c * g y
  have hav := change_avg_pos p s hs y
  have hcg := mul_pos hc (hg y)
  have hm : 0 < m := add_pos hav hcg
  have hcmp : (∑ i, p.prob i * r i y * (Real.log (r i y) - Real.log m)) ≤
      kl p s y + ∑ i, p.prob i * change_charge p r s bad a c i y := by
    unfold kl
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro i _
    rw [mul_assoc, mul_assoc (p.prob i) (s i y), ← mul_add]
    apply mul_le_mul_of_nonneg_left _ (p.nonneg i)
    by_cases hi : bad i
    · rw [change_charge, ite_eq_left hi]
      have hlog : Real.log c + Real.log (g y) ≤ Real.log m := by
        rw [← Real.log_mul hc.ne' (hg y).ne']
        exact Real.log_le_log hcg (le_add_of_nonneg_left hav.le)
      have hd : Real.log (r i y) - Real.log m ≤ a i - Real.log c := by
        linarith only [hlog, hcost i hi y]
      linarith only [mul_le_mul_of_nonneg_left hd (hr i y).le, change_log_tangent (hs i y) hav]
    · rw [change_charge, ite_eq_right hi, add_zero, he i hi]
      apply mul_le_mul_of_nonneg_left _ (hs i y).le
      exact sub_le_sub_left (Real.log_le_log hav (le_add_of_nonneg_right hcg.le)) _
  exact ((change_test p r hr y hm).trans (add_le_add hcmp le_rfl)).trans_eq
    (add_right_comm _ _ _)

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

private theorem change_avg_mass (p : Law ι) (r : ι → E → ℝ)
    (hir : ∀ i, Integrable (r i)) (hmr : ∀ i, (∫ y, r i y) = 1) :
    Integrable (avg p r) ∧ (∫ y, avg p r y) = 1 := by
  refine ⟨integrable_finsetSum _ (fun i _ => (hir i).const_mul (p.prob i)), ?_⟩
  unfold avg
  rw [integral_finsetSum _ (fun i _ => (hir i).const_mul (p.prob i))]
  simp_rw [integral_const_mul, hmr, mul_one]
  exact p.total

/-- Compare the information in two channels using the test density
`avg p s + c * g`. Only the changed rows require an upper bound relative to
`g`. The two average densities and every individual row have unit mass. -/
theorem change_rows (p : Law ι) (r s : ι → E → ℝ) (bad : ι → Prop) [DecidablePred bad]
    (g : E → ℝ) (a : ι → ℝ) {c : ℝ} (hc : 0 < c) (hg : ∀ y, 0 < g y)
    (hgi : Integrable g) (hgm : (∫ y, g y) = 1) (hr : ∀ i y, 0 < r i y)
    (hs : ∀ i y, 0 < s i y) (hir : ∀ i, Integrable (r i)) (his : ∀ i, Integrable (s i))
    (hmr : ∀ i, (∫ y, r i y) = 1) (hms : ∀ i, (∫ y, s i y) = 1)
    (hkr : Integrable (kl p r)) (hks : Integrable (kl p s))
    (he : ∀ i, ¬bad i → r i = s i)
    (hcost : ∀ i, bad i → ∀ y, Real.log (r i y) ≤ Real.log (g y) + a i) :
    (∫ y, kl p r y) ≤ (∫ y, kl p s y) + c +
      ∑ i, p.prob i * (if bad i then a i - Real.log c else 0) := by
  obtain ⟨hra, hram⟩ := change_avg_mass p r hir hmr
  obtain ⟨hsa, hsam⟩ := change_avg_mass p s his hms
  have hcharge (i : ι) : Integrable (change_charge p r s bad a c i) ∧
      (∫ y, change_charge p r s bad a c i y) = if bad i then a i - Real.log c else 0 := by
    by_cases hi : bad i
    · have hfun : change_charge p r s bad a c i =
          fun y => r i y * (a i - Real.log c) + (avg p s y - s i y) := by
        funext y
        rw [change_charge, ite_eq_left hi]
      rw [hfun, ite_eq_left hi]
      have hdiff : Integrable (fun y => avg p s y - s i y) := hsa.sub (his i)
      refine ⟨((hir i).mul_const _).add hdiff, ?_⟩
      dsimp only
      rw [integral_add ((hir i).mul_const _) hdiff, integral_mul_const,
        integral_sub hsa (his i), hmr, hsam, hms, sub_self, add_zero, one_mul]
    · have hfun : change_charge p r s bad a c i = fun _ => 0 := by
        funext y
        rw [change_charge, ite_eq_right hi]
      rw [hfun, ite_eq_right hi]
      simp
  have hsum : Integrable (fun y => ∑ i, p.prob i * change_charge p r s bad a c i y) :=
    integrable_finsetSum _ (fun i _ => (hcharge i).1.const_mul (p.prob i))
  have hmass := (hsa.add (hgi.const_mul c)).sub hra
  have h := integral_mono hkr ((hks.add hmass).add hsum)
    (change_pointwise p r s bad g a hc hg hr hs he hcost)
  rw [integral_add' (hks.add hmass) hsum, integral_add' hks hmass,
    integral_sub' (hsa.add (hgi.const_mul c)) hra, integral_add' hsa (hgi.const_mul c),
    integral_const_mul, hsam, hram, hgm, mul_one, show (1 : ℝ) + c - 1 = c by ring,
    integral_finsetSum _ (fun i _ => (hcharge i).1.const_mul (p.prob i))] at h
  simpa only [integral_const_mul, fun i => (hcharge i).2] using h

end Letters.ShiftLaw
