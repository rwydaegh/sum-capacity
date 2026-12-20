import Letters.ShiftLaw

/-! A linear exponential test of the posterior law against its prior.
The test is applied before averaging over the observation. -/

noncomputable section
namespace Letters.ShiftLaw

open MeasureTheory Entropy Finset
open scoped RealInnerProductSpace

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

private theorem weighted_pos (p : Law ι) (f : ι → ℝ) (hf : ∀ i, 0 < f i) :
    0 < ∑ i, p.prob i * f i := by
  have hex : ∃ i, 0 < p.prob i := by
    by_contra! h
    have hu := sum_nonpos (s := univ) (fun i _ => h i)
    rw [p.total] at hu
    exact one_pos.not_ge hu
  obtain ⟨i, hi⟩ := hex
  exact sum_pos' (fun j _ => mul_nonneg (p.nonneg j) (hf j).le)
    ⟨i, mem_univ _, mul_pos hi (hf i)⟩

/-- The two comparison measures have the same total mass. Keeping the common
prior factor outside the logarithms also covers zero prior weights. -/
private theorem tilt_bound {Y : Type*} (p : Law ι) (r : ι → Y → ℝ) (y : Y)
    (hr : ∀ i, 0 < r i y) (u : ι → ℝ) :
    ∑ i, p.prob i * r i y * u i ≤
      kl p r y + avg p r y * Real.log (∑ i, p.prob i * Real.exp (u i)) := by
  let Z := ∑ i, p.prob i * Real.exp (u i)
  have hZ : 0 < Z := weighted_pos p _ (fun _ => Real.exp_pos _)
  have ha : 0 < avg p r y := weighted_pos p _ hr
  have hi (i : ι) : p.prob i * r i y * u i ≤
      p.prob i * r i y * (Real.log (r i y) - Real.log (avg p r y)) +
      p.prob i * r i y * Real.log Z +
      (avg p r y / Z * (p.prob i * Real.exp (u i)) - p.prob i * r i y) := by
    have ht := mul_le_mul_of_nonneg_right
      (Real.add_one_le_exp (Real.log (avg p r y / Z) + u i - Real.log (r i y))) (hr i).le
    rw [Real.exp_sub, Real.exp_add, Real.exp_log (div_pos ha hZ), Real.exp_log (hr i),
      div_mul_cancel₀ _ (hr i).ne', Real.log_div ha.ne' hZ.ne'] at ht
    linarith only [mul_le_mul_of_nonneg_left ht (p.nonneg i)]
  have hs := sum_le_sum (s := univ) (fun i _ => hi i)
  rw [sum_add_distrib, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum] at hs
  change _ ≤ kl p r y + avg p r y * Real.log Z + (avg p r y / Z * Z - avg p r y) at hs
  rwa [div_mul_cancel₀ _ hZ.ne', sub_self, add_zero] at hs

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- At each observation, use the test vector `b • H y` in the centered
exponential moment bound. An integrated second moment bound suffices. -/
theorem central_bound (p : Law ι) (x : ι → F) (r : ι → E → ℝ) (H : E → F)
    {A b e : ℝ} (hr : ∀ i y, 0 < r i y) (hb : 0 < b) (he : 0 < e)
    (hmgf : ∀ v : F, Real.log (∑ i, p.prob i * Real.exp ⟪v, center p x i⟫) ≤
      (1 + e) * ‖v‖ ^ 2 / 2)
    (hE : Integrable (fun y => avg p r y * ‖H y‖ ^ 2))
    (hA : (∫ y, avg p r y * ‖H y‖ ^ 2) ≤ A)
    (hk : Integrable (kl p r)) (hd : Integrable (dot p r (center p x) H)) :
    (∫ y, dot p r (center p x) H y) ≤ (∫ y, kl p r y) / b + b * (1 + e) * A / 2 := by
  let c := (1 + e) * b ^ 2 / 2
  have hpoint (y : E) : b * dot p r (center p x) H y ≤
      kl p r y + c * (avg p r y * ‖H y‖ ^ 2) := by
    have ha : 0 < avg p r y := weighted_pos p _ (fun i => hr i y)
    calc
      _ = ∑ i, p.prob i * r i y * ⟪b • H y, center p x i⟫ := by
        rw [dot, mul_sum]
        apply sum_congr rfl
        intro i _
        rw [real_inner_smul_left]
        ring
      _ ≤ _ := tilt_bound p r y (fun i => hr i y) (fun i => ⟪b • H y, center p x i⟫)
      _ ≤ kl p r y + avg p r y * ((1 + e) * ‖b • H y‖ ^ 2 / 2) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left (hmgf _) ha.le)
      _ = _ := by
        rw [norm_smul, Real.norm_of_nonneg hb.le]
        unfold c
        ring
  have hi := integral_mono (hd.const_mul b) (hk.add (hE.const_mul c)) hpoint
  simp only [Pi.add_apply] at hi
  rw [integral_const_mul, integral_add hk (hE.const_mul c), integral_const_mul] at hi
  have hc : 0 ≤ c := by unfold c; positivity
  apply (mul_le_mul_iff_right₀ hb).mp
  refine (hi.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hA hc))).trans_eq ?_
  rw [mul_add, mul_div_cancel₀ _ hb.ne']
  unfold c
  ring

/-- Translating each row leaves its entropy unchanged. Thus the integrated
posterior divergence equals the entropy increase of the mixture. -/
theorem kl_integral (p : Law ι) (q : Law κ) (z : κ → E) (t : ι → E) (b : ℝ)
    (havg : avg p (row q z t b) = pdf (mix p q) (clouds z t b)) :
    Integrable (kl p (row q z t b)) ∧ (∫ y, kl p (row q z t b) y) = info p q z t b := by
  let f (i : ι) (y : E) :=
    p.prob i * (pdf q z (y - b • t i) * loss q z (y - b • t i))
  have hf (i : ι) : Integrable (f i) :=
    ((integrable_pdf_loss q z z).comp_sub_right (b • t i)).const_mul _
  have hsum : Integrable (fun y => ∑ i, f i y) :=
    integrable_finsetSum _ (fun i _ => hf i)
  have hrow (i : ι) : (∫ y, f i y) = p.prob i * entropy q z := by
    unfold f
    rw [integral_const_mul, integral_sub_right_eq_self (fun y => pdf q z y * loss q z y)]
    rfl
  have heq : kl p (row q z t b) = fun y =>
      pdf (mix p q) (clouds z t b) y * loss (mix p q) (clouds z t b) y - ∑ i, f i y := by
    funext y
    unfold kl loss
    rw [← havg, avg, sum_mul, ← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    unfold f loss row
    ring
  have hm := integrable_pdf_loss (mix p q) (clouds z t b) (clouds z t b)
  rw [heq]
  refine ⟨hm.sub hsum, ?_⟩
  rw [integral_sub hm hsum, integral_finsetSum _ (fun i _ => hf i)]
  simp_rw [hrow, ← sum_mul, p.total, one_mul]
  rfl

end Letters.ShiftLaw
