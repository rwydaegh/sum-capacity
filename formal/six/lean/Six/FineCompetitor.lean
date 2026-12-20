import Six.FineTrial
import Six.PosteriorEntropy

/-! A Gaussian observation of the class mean competes with the maximizing
label. Its information about the original word is at most its information
about the class. Its information about the noisy word is at least this
last quantity minus the prediction error divided by the noise variance.
These two bounds suffice for the optimization inequality. -/

noncomputable section
namespace Six.FineInformation
open Letters Letters.Entropy Letters.Channel Letters.ShiftLaw
  MeasureTheory Real Finset Six.Label

variable {n : ℕ} {α : Type} [Fintype α] (x : Word n) (s : Split x.p α)
    {t r q δ : ℝ}

private theorem normalized_sq (ht : 0 < t) (u v : Space n) :
    ‖(√t)⁻¹ • u - (√t)⁻¹ • v‖^2 = ‖v-u‖^2 / t := by
  rw [← smul_sub, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inv_pow, sq_sqrt ht.le,
    norm_sub_rev, div_eq_inv_mul]

private theorem mean_H (ht : 0 < t) :
    (x.meanWord s).H t - n*log t =
      2 * (gaussian (units (√t) (x.μ s)) s.weight.prob -
        (n : ℝ) * (1 + log (2*π)) / 2) := by
  rw [(x.meanWord s).H_eq ht, gaussian_eq]
  unfold Word.meanWord
  dsimp only
  ring

/-- Predicting the class means bounds the excess entropy of their
Gaussian observation given the noisy word. -/
theorem conditional_mean_bound (ht : 0 < t) (hr : 0 < r) (hr1 : r ≤ 1) (hrt : r ≤ t) :
    let z := units (√r) x.X
    let m := units (√t) (x.μ s)
    2 * ((∫ y, pdf x.p z y * gaussian m (Resample.kernel s z y).prob) -
      (n : ℝ) * (1 + log (2*π)) / 2) ≤ mmse x s 1 / r := by
  intro z m
  let B := (n : ℝ) * (1 + log (2*π)) / 2
  have hh : mmse x s r / t ≤ mmse x s 1 / r :=
    div_le_div₀ (mmse_nonneg x s 1) (mmse_mono x s (Set.mem_Ioi.mpr hr) (Set.mem_Ioi.mpr zero_lt_one) hr1)
      hr hrt
  refine le_trans ((le_div_iff₀ ht).mpr (le_ciInf fun f => ?_)) hh
  let A (y : Space n) := ∑ a, (Resample.kernel s z y).prob a * ‖f.eval y - x.μ s a‖^2
  have hA : Integrable (fun y => pdf x.p z y * A y) := (conditional_risk x s r f).1
  have hB := (integrable_pdf x.p z).mul_const B
  have hC := hA.div_const (2*t)
  have he (y : Space n) :
      pdf x.p z y * gaussian m (Resample.kernel s z y).prob ≤
        pdf x.p z y * B + pdf x.p z y * A y / (2*t) := by
    have hu := gaussian_upper (Resample.kernel s z y) m ((√t)⁻¹ • f.eval y)
    have hdim : Module.finrank ℝ (Space n) = n := by simp [Space]
    simp only [hdim, m, units, normalized_sq ht, ← mul_div_assoc, ← sum_div] at hu
    change gaussian m (Resample.kernel s z y).prob ≤ B + A y / t / 2 at hu
    have hv := mul_le_mul_of_nonneg_left hu (pdf_pos x.p z y).le
    exact hv.trans_eq (by ring)
  have h := integral_mono (weighted_entropy_int x.p z _ (conditional_cont s z) m)
    (hB.add hC) he
  simp only [Pi.add_apply] at h
  rw [integral_add hB hC, integral_mul_const, integral_pdf, one_mul, integral_div,
    show (∫ y, pdf x.p z y * A y) = risk x s r f from (conditional_risk x s r f).2] at h
  have hh' := (le_div_iff₀ (by positivity : 0 < 2*t)).mp (sub_le_iff_le_add'.mpr h)
  unfold B at hh'
  linarith only [hh']

theorem competitor_bound (ho : s.Optimal (units (√r) x.X) (1+δ))
    (hq : 0 ≤ q) (hr : 0 < r) (hr1 : r ≤ 1) (hd : 0 ≤ δ) :
    (x.meanWord s).H (q+r) - n*log (q+r) - (1+δ)*(mmse x s 1/r) ≤
      (1+δ)*s.outputInfo (units (√r) x.X) - δ*s.inputInfo := by
  have ht := add_pos_of_nonneg_of_pos hq hr
  have h := class_comparison s (units (√r) x.X) (units (√(q+r)) (x.μ s)) ho hd
  rw [posterior_disc, gaussian_zero, show Module.finrank ℝ (Space n) = n by simp [Space]] at h
  have hc := conditional_mean_bound x s ht hr hr1 (le_add_of_nonneg_left hq)
  dsimp only at hc
  rw [mean_H x s ht]
  linarith only [h, mul_le_mul_of_nonneg_left hc (by linarith : 0 ≤ 1+δ)]

theorem competitor (ho : s.Optimal (units (√r) x.X) (1+δ))
    (hq : 0 ≤ q) (hr : 0 < r) (hr1 : r < 1 / 8) (hd : 0 < δ) :
    ∃ u v : ℝ, ((x.meanWord s).H (q+r) - n*log (q+r)) - u ≤ mmse x s 1/r ∧
      u - v ≤ mmse x s 1/r ∧
      (1+δ)*v - δ*u ≤ (1+δ)*s.outputInfo (units (√r) x.X) - δ*s.inputInfo := by
  let i := (x.meanWord s).H (q+r) - n*log (q+r)
  refine ⟨i, i - mmse x s 1/r, ?_, ?_, ?_⟩
  · exact (sub_self i).le.trans (div_nonneg (mmse_nonneg x s 1) hr.le)
  · exact (sub_sub_cancel i _).le
  · unfold i
    linarith only [competitor_bound x s ho hq hr (by linarith) hd.le]

theorem competition_of_continuation (ho : s.Optimal (units (√r) x.X) (1+δ))
    (hq : 0 ≤ q) (hr : 0 < r) (hr1 : r < 1 / 8) (hd : 0 < δ)
    (hc : Continuation ((x.meanWord s).H (q+r) - n*log (q+r))
      (s.outputInfo (units (√(2*r)) x.X)) r ((q+r) * x.condD s r q)) :
    Competition (fun t => s.outputInfo (units (√t) x.X)) (fun t => x.condD s t q)
      (mmse x s) s.inputInfo q r δ := by
  obtain ⟨u, v, hu, hv, h⟩ := competitor x s ho hq hr hr1 hd
  exact ⟨_, u, v, hu, hv, h, hc⟩

end Six.FineInformation
