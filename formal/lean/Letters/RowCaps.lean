import Letters.CenterChannel
import Letters.ChannelResidual
import Letters.LabelBalance
import Letters.OutputDivergence

/-! Gaussian upper bounds for each of the eight rows. The entropy left
after decoding dominates that of the fresh noise, even with arbitrary
labels. Removing both input means can only improve the resulting bound. -/

noncomputable section

namespace Letters.Smoothed

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

variable {Ω W : Type*} [MeasurableSpace Ω] [MeasurableSpace W]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {L : Ω → W}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {X : Ω → E}

/-- Revealing the signal leaves just a known shift of the noise. -/
theorem noise_le_entropy (hX : Measurable X) (hi : Integrable (fun ω => ‖X ω‖ ^ 2) μ) :
    entropy (stdGaussian E) (fun _ => (0 : E)) ≤ entropy μ X := by
  have he := entropyGiven_translate (μ := μ) hX
    (measurable_const (a := (0 : E))) measurable_id
  simp only [id_eq, zero_add] at he
  refine le_trans (le_of_eq ?_) (entropyGiven_le_entropy hX hX hi)
  rw [he, GaussianChannel.entropyGiven_indep hX measurable_const (indepFun_const_left _ _)]
  simp only [entropy, density, integral_const, probReal_univ, one_smul]

/-- Apply the noise lower bound under each conditional signal law.
The finite unconditional second moment ensures integrability over labels. -/
theorem noise_le_entropyGiven (hL : Measurable L) (hX : Measurable X)
    (hi : Integrable (fun ω => ‖X ω‖ ^ 2) μ) :
    entropy (stdGaussian E) (fun _ => (0 : E)) ≤ entropyGiven μ L X := by
  have : IsProbabilityMeasure (μ.map L) :=
    (Measure.isProbabilityMeasure_map_iff hL.aemeasurable).mpr inferInstance
  have hi' : Integrable (fun z : E => ‖id z‖ ^ 2) (condDistrib X L μ ∘ₘ μ.map L) := by
    rw [condDistrib_comp_map hL.aemeasurable hX.aemeasurable]
    exact (integrable_map_measure (by fun_prop) hX.aemeasurable).mpr hi
  refine le_trans (le_of_eq ?_) (integral_mono_ae
    (integrable_const (entropy (stdGaussian E) (fun _ => (0 : E))))
    (conditional_integrable measurable_id hi') ?_)
  · rw [integral_const, probReal_univ, one_smul]
  · filter_upwards [Measure.ae_integrable_of_integrable_comp hi'] with w hw
    exact noise_le_entropy measurable_id hw

end Letters.Smoothed

namespace Letters.Channel

open MeasureTheory Smoothed OutputDivergence

variable {n : ℕ}

theorem residual_ge_noise (a : ℝ) (x y : Input n) : noise n ≤ residual a x y := by
  rw [residual_eq]
  apply noise_le_entropyGiven y.measurable_label (y.measurable_X.const_smul a)
  change Integrable (fun t => ‖a • y.X t‖ ^ 2) y.μ
  simp only [norm_smul, mul_pow]
  exact y.energy.const_mul _

theorem output_le_unconditional (a : ℝ) (x y : Input n) (u v : Bool) :
    output a x y u v ≤ output a x y false false := by
  have hm : Measurable (fun w : x.Ω × y.Ω => x.X w.1 + a • y.X w.2) :=
    (x.measurable_X.comp measurable_fst).add ((y.measurable_X.comp measurable_snd).const_smul a)
  have hl : Measurable (fun w : x.Ω × y.Ω => x.label w.1) :=
    x.measurable_label.comp measurable_fst
  have hr : Measurable (fun w : x.Ω × y.Ω => y.label w.2) :=
    y.measurable_label.comp measurable_snd
  cases u <;> cases v
  · exact le_rfl
  · rw [output_eq]
    exact entropyGiven_le_entropy hr hm (signal_energy a x y)
  · rw [output_eq]
    exact entropyGiven_le_entropy hl hm (signal_energy a x y)
  · rw [output_eq]
    exact entropyGiven_le_entropy (hl.prodMk hr) hm (signal_energy a x y)

theorem row_le_H (a : ℝ) (x y : Input n) (u v : Bool) : row a x y u v ≤ H a x y :=
  mul_le_mul_of_nonneg_left (sub_le_sub (output_le_unconditional a x y u v)
    (residual_ge_noise a x y)) (by positivity)

theorem Input.power_nonneg (x : Input n) : 0 ≤ x.power :=
  div_nonneg (integral_nonneg fun _ => sq_nonneg _) (Nat.cast_nonneg _)

/-- The Gaussian bound uses the power of the interference after scaling.
It holds for all signed gains and needs no centering hypothesis. -/
theorem row_le_log_scaled (a : ℝ) (x y : Input n) (hn : 0 < n) (u v : Bool) :
    row a x y u v ≤ Real.log (1 + x.power + a ^ 2 * y.power) := by
  rw [← row_centered a x y u v]
  refine (row_le_H _ _ _ _ _).trans ((output_cap hn a x.centered y.centered
    x.centered_mean y.centered_mean).trans ?_)
  have hp := x.centered.power_nonneg
  have hq := y.centered.power_nonneg
  exact Real.log_le_log (by positivity) (add_le_add (add_le_add le_rfl x.centered_power_le)
    (mul_le_mul_of_nonneg_left y.centered_power_le (sq_nonneg _)))

theorem row_le_log {a : ℝ} (ha : |a| ≤ 1) (x y : Input n) (hn : 0 < n) (u v : Bool) :
    row a x y u v ≤ Real.log (1 + x.power + y.power) := by
  have hp := x.power_nonneg
  have hq := y.power_nonneg
  have ha' : a ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ (abs_nonneg _) ha 2
  exact (row_le_log_scaled a x y hn u v).trans (Real.log_le_log (by positivity)
    (add_le_add le_rfl (mul_le_of_le_one_left hq ha')))

private theorem pair_cap {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) (x y : Input n)
    (hn : 0 < n) (u v r s : Bool) :
    row a x y u v + row b y x r s ≤ 2 * Real.log (1 + x.power + y.power) := by
  have h := row_le_log hb y x hn r s
  rw [add_right_comm (1 : ℝ)] at h
  rw [two_mul]
  exact add_le_add (row_le_log ha x y hn u v) h

theorem capS {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) (x y : Input n) (hn : 0 < n) :
    (rows a b x y).S ≤ 2 * Real.log (1 + x.power + y.power) :=
  pair_cap ha hb x y hn false false true true

theorem capT {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) (x y : Input n) (hn : 0 < n) :
    (rows a b x y).T ≤ 2 * Real.log (1 + x.power + y.power) := by
  rw [Rows.T, add_comm]
  exact pair_cap ha hb x y hn true true false false

theorem capD {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) (x y : Input n) (hn : 0 < n) :
    (rows a b x y).D ≤ 2 * Real.log (1 + x.power + y.power) :=
  pair_cap ha hb x y hn true false true false

end Letters.Channel
