import Six.FineBlockReading
import Six.FineCompetitor

/-! A competing Gaussian observation of the class mean uses the full
diagonal covariance. Whitening the observation costs at most the
prediction risk divided by the smallest reference variance. -/

noncomputable section

namespace Six.FineBlock
open Letters Letters.Entropy Letters.Channel Letters.ShiftLaw
  MeasureTheory Real Finset Six.Label FineInformation

variable {n : ℕ} {α κ : Type} [Fintype κ] [Fintype α]
    (e : OrthonormalBasis κ ℝ (Space n)) (x : Word n) (s : Split x.p α)
    (T : κ → ℝ) {r δ : ℝ}

theorem normalized_sq (hr : 0 < r) (ht : ∀ k, r ≤ T k) (u v : Space n) :
    ‖HeatBlocks.inverseRoot e T u - HeatBlocks.inverseRoot e T v‖^2 ≤ ‖v-u‖^2 / r := by
  rw [← map_sub, norm_sub_rev v u, ← e.sum_sq_inner_right, ← e.sum_sq_inner_right, sum_div]
  refine sum_le_sum fun k _ => ?_
  have h := hr.trans_le (ht k)
  rw [HeatBlocks.inverseRoot, FineRotation.diag_inner, mul_pow, inv_pow, sq_sqrt h.le,
    ← div_eq_inv_mul]
  exact div_le_div_of_nonneg_left (sq_nonneg _) hr (ht k)

theorem conditional_mean_bound (hr : 0 < r) (hr1 : r ≤ 1) (ht : ∀ k, r ≤ T k) :
    let z := units (√r) x.X
    let m := fun a => HeatBlocks.inverseRoot e T (x.μ s a)
    2 * ((∫ y, pdf x.p z y * gaussian m (Resample.kernel s z y).prob) -
      (n : ℝ) * (1 + log (2*π)) / 2) ≤ mmse x s 1 / r := by
  intro z m
  let B := (n : ℝ) * (1 + log (2*π)) / 2
  have hh : mmse x s r / r ≤ mmse x s 1 / r :=
    div_le_div_of_nonneg_right
      (mmse_mono x s (Set.mem_Ioi.mpr hr) (Set.mem_Ioi.mpr zero_lt_one) hr1) hr.le
  refine le_trans ((le_div_iff₀ hr).mpr (le_ciInf fun f => ?_)) hh
  let A (y : Space n) := ∑ a, (Resample.kernel s z y).prob a * ‖f.eval y - x.μ s a‖^2
  have hA : Integrable (fun y => pdf x.p z y * A y) := (conditional_risk x s r f).1
  have hB := (integrable_pdf x.p z).mul_const B
  have hC := hA.div_const (2*r)
  have he (y : Space n) :
      pdf x.p z y * gaussian m (Resample.kernel s z y).prob ≤
        pdf x.p z y * B + pdf x.p z y * A y / (2*r) := by
    let u := HeatBlocks.inverseRoot e T (f.eval y)
    have hu := gaussian_upper (Resample.kernel s z y) m u
    rw [show Module.finrank ℝ (Space n) = n by simp [Space]] at hu
    have hc : (∑ a, (Resample.kernel s z y).prob a * ‖m a - u‖^2) ≤ A y / r := by
      unfold A
      rw [sum_div]
      refine sum_le_sum fun a _ => ?_
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (normalized_sq e T hr ht (x.μ s a) (f.eval y))
        ((Resample.kernel s z y).nonneg a)
    have hb : gaussian m (Resample.kernel s z y).prob ≤ B + A y / r / 2 :=
      hu.trans (add_le_add_right (div_le_div_of_nonneg_right hc (by norm_num)) _)
    have hv := mul_le_mul_of_nonneg_left hb (pdf_pos x.p z y).le
    exact hv.trans_eq (by ring)
  have h := integral_mono (weighted_entropy_int x.p z _ (conditional_cont s z) m)
    (hB.add hC) he
  simp only [Pi.add_apply] at h
  rw [integral_add hB hC, integral_mul_const, integral_pdf, one_mul, integral_div,
    show (∫ y, pdf x.p z y * A y) = risk x s r f from (conditional_risk x s r f).2] at h
  have hh' := (le_div_iff₀ (by positivity : 0 < 2*r)).mp (sub_le_iff_le_add'.mpr h)
  unfold B at hh'
  linarith only [hh']

theorem competitor_bound (ho : s.Optimal (units (√r) x.X) (1+δ))
    (hr : 0 < r) (hr1 : r ≤ 1) (ht : ∀ k, r ≤ T k) (hd : 0 ≤ δ) :
    (whiten e (x.meanWord s) T).H 1 - (1+δ)*(mmse x s 1/r) ≤
      (1+δ)*s.outputInfo (units (√r) x.X) - δ*s.inputInfo := by
  let m := fun a => HeatBlocks.inverseRoot e T (x.μ s a)
  have h := class_comparison s (units (√r) x.X) m ho hd
  rw [posterior_disc, gaussian_zero, show Module.finrank ℝ (Space n) = n by simp [Space]] at h
  have hc := conditional_mean_bound e x s T hr hr1 ht
  dsimp only at hc
  have he : (whiten e (x.meanWord s) T).H 1 =
      2 * gaussian m s.weight.prob - n*(1+log (2*π)) := by
    rw [Word.H_one, gaussian_eq]
    rfl
  rw [he]
  unfold m at h ⊢
  linarith only [h, mul_le_mul_of_nonneg_left hc (by linarith : 0 ≤ 1+δ)]

end Six.FineBlock
