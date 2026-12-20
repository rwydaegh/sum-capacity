import Letters.Operational
import Letters.ScoreTest
import Letters.ChannelInfo
import Letters.GaussianChannel

/-! A code with independent uniform messages defines a single channel
letter. Each message is observed through its own receiver, with interference
from the other codeword and fresh standard Gaussian noise. -/

noncomputable section

namespace Letters

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

namespace Fano

variable {ι Y : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] [MeasurableSpace Y]

private theorem success_moment {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    [IsProbabilityMeasure Q] {A : Set Ω} (hA : MeasurableSet A)
    {m : ℝ} (hm : 0 < m) (hs : m * Q.real A ≤ 1) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (A.indicator (fun _ => Real.log m) ω - Real.log 2)) ∂Q ≤ 1 := by
  let f := fun ω => A.indicator (fun _ => Real.log m) ω - Real.log 2
  let z := fun ω => (A.indicator (fun _ => m) ω + 1) / 2
  have hz : Integrable z Q :=
    (((integrable_const (μ := Q) m).indicator hA).add (integrable_const (1 : ℝ))).div_const 2
  have hb (ω) : Real.exp (f ω) ≤ z ω := by
    unfold f z
    rw [Real.exp_sub, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    by_cases hw : ω ∈ A
    · rw [Set.indicator_of_mem hw, Set.indicator_of_mem hw, Real.exp_log hm]
      linarith
    · rw [Set.indicator_of_notMem hw, Set.indicator_of_notMem hw, Real.exp_zero, zero_add]
  change ∫⁻ ω, ENNReal.ofReal (Real.exp (f ω)) ∂Q ≤ 1
  refine le_trans (lintegral_mono (fun ω => ENNReal.ofReal_le_ofReal (hb ω))) ?_
  rw [← ofReal_integral_eq_lintegral_ofReal hz
    (ae_of_all _ fun ω => (Real.exp_pos _).le.trans (hb ω)),
    ENNReal.ofReal_le_iff_le_toReal ENNReal.one_ne_top, ENNReal.toReal_one]
  unfold z
  rw [integral_div, integral_add ((integrable_const _).indicator hA) (integrable_const _),
    integral_indicator_const _ hA, smul_eq_mul, integral_const, probReal_univ, one_smul,
    mul_comm _ m]
  exact (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
    (by linarith only [hs])

/-- The entropy test assigns log M on success and zero on failure, then
subtracts log 2 to normalize the exponential moment. -/
theorem fano_lower_log_two (μ : Measure (ι × Y)) [IsProbabilityMeasure μ]
    {A : Set (ι × Y)} (hA : MeasurableSet A)
    (hone : ∀ y, Set.Subsingleton {i | (i,y) ∈ A}) :
    μ.real A * Real.log (Fintype.card ι) - Real.log 2 ≤
      (klDiv μ (reference μ)).toReal := by
  let m := (Fintype.card ι : ℝ)
  let f := fun ω => A.indicator (fun _ => Real.log m) ω - Real.log 2
  have hf : Measurable f := (measurable_const.indicator hA).sub measurable_const
  have hfi : Integrable f μ :=
    ((integrable_const (μ := μ) (Real.log m)).indicator hA).sub (integrable_const (Real.log 2))
  have he := success_moment hA (by positivity : 0 < m) (success μ hA hone)
  have ht := ScoreTest.entropy_test hf hfi he
  rw [ENNReal.ofReal_le_iff_le_toReal (fano_ne_top μ)] at ht
  unfold f at ht
  rw [integral_sub ((integrable_const _).indicator hA) (integrable_const _),
    integral_indicator_const _ hA, smul_eq_mul, integral_const, probReal_univ, one_smul] at ht
  exact ht

end Fano

namespace Operational.User

open Channel Smoothed

variable {n : ℕ} (u v : User n) (a : ℝ)

/-- The finite pair of independent uniform messages before adding noise. -/
def messages := (Fano.uniform u.M).prod (Fano.uniform v.M)

instance messages_probability : IsProbabilityMeasure (u.messages v) := by
  unfold messages
  infer_instance

def signal (w : u.M × v.M) := u.X w.1 + a • v.X w.2

def observed (w : (u.M × v.M) × Space n) := u.signal v a w.1 + w.2

/-- The first coordinate is the actual transmitted message, even when
different messages have identical codewords. -/
def messageOutput : Measure (u.M × Space n) :=
  ((u.messages v).prod (stdGaussian (Space n))).map (fun w => (w.1.1, u.observed v a w))

theorem measurable_signal : Measurable (u.signal v a) :=
  measurable_of_finite _

theorem measurable_observed : Measurable (u.observed v a) :=
  ((u.measurable_signal v a).comp measurable_fst).add measurable_snd

instance messageOutput_probability : IsProbabilityMeasure (u.messageOutput v a) :=
  (Measure.isProbabilityMeasure_map_iff
    (measurable_fst.fst.prodMk (u.measurable_observed v a)).aemeasurable).mpr inferInstance

theorem messageOutput_fst : (u.messageOutput v a).fst = Fano.uniform u.M := by
  rw [messageOutput, Measure.fst_map_prodMk measurable_fst.fst (u.measurable_observed v a)]
  change ((u.messages v).prod (stdGaussian (Space n))).map (Prod.fst ∘ Prod.fst) = _
  rw [← Measure.map_map measurable_fst measurable_fst, measurePreserving_fst.map_eq]
  exact measurePreserving_fst.map_eq

/-- Mutual information in total nats for this receiver. -/
def messageInfo : ℝ :=
  let J := u.messageOutput v a
  (klDiv J (J.fst.prod J.snd)).toReal

theorem messageInfo_reference :
    u.messageInfo v a = (klDiv (u.messageOutput v a) (Fano.reference (u.messageOutput v a))).toReal := by
  simp only [messageInfo, Fano.reference, messageOutput_fst]

theorem messageInfo_finite :
    let J := u.messageOutput v a
    klDiv J (J.fst.prod J.snd) ≠ ∞ := by
  simp only [messageOutput_fst]
  exact Fano.fano_ne_top _

private theorem entropy_after :
    entropyGiven (u.messages v) Prod.fst (u.signal v a) = Channel.residual a u.input v.input := by
  let Z := fun w : u.M × v.M => a • v.X w.2
  have hm : Measurable Z := measurable_of_finite _
  have hi : IndepFun Z Prod.fst (u.messages v) :=
    (indepFun_prod (μ := Fano.uniform u.M) (ν := Fano.uniform v.M)
      (X := id) (Y := fun j => a • v.X j) measurable_id (measurable_of_finite _)).symm
  have he : u.signal v a = fun w => Z w + u.X w.1 := by
    funext w
    exact add_comm _ _
  rw [he, entropyGiven_translate measurable_fst hm (measurable_of_finite u.X),
    GaussianChannel.entropyGiven_indep measurable_fst hm hi]
  exact (GaussianChannel.entropyGiven_indep measurable_const hm (indepFun_const_right Z ())).symm

theorem messageInfo_eq :
    u.messageInfo v a = output a u.input v.input true true - Channel.residual a u.input v.input := by
  have he := labelled_klDiv (μ := u.messages v) measurable_fst (u.measurable_signal v a)
    (signal_energy a u.input v.input)
  have hs : (u.messageOutput v a).snd =
      ((u.messages v).prod (stdGaussian (Space n))).map (u.observed v a) :=
    Measure.snd_map_prodMk measurable_fst.fst (u.measurable_observed v a)
  have ho : output a u.input v.input true true = entropy (u.messages v) (u.signal v a) :=
    GaussianChannel.entropyGiven_indep (μ := u.messages v) (L := fun _ => ((), ()))
      measurable_const (u.measurable_signal v a)
      (indepFun_const_right _ ((), ()))
  rw [ho, ← u.entropy_after v a]
  simp only [messageInfo, messageOutput_fst, hs]
  have hfst : (u.messages v).map Prod.fst = Fano.uniform u.M := measurePreserving_fst.map_eq
  rw [← hfst]
  exact he.2

theorem messageInfo_row (hn : 0 < n) :
    u.messageInfo v a = (n : ℝ) / 2 * row a u.input v.input true true := by
  rw [messageInfo_eq, row, ← mul_assoc, div_mul_div_cancel₀ (by norm_num : (2 : ℝ) ≠ 0),
    div_self (by positivity : (n : ℝ) ≠ 0), one_mul]

def correct : Set (u.M × Space n) := {w | u.decode w.2 = w.1}

theorem correct_measurable : MeasurableSet u.correct :=
  measurableSet_eq_fun (u.measurable_decode.comp measurable_snd) measurable_fst

theorem correct_unique (y : Space n) : Set.Subsingleton {i | (i,y) ∈ u.correct} := by
  intro i hi j hj
  exact (show u.decode y = i from hi).symm.trans hj

theorem success_eq :
    (u.messageOutput v a).real u.correct = 1 - u.error v a := by
  have he : u.error v a = (u.messageOutput v a).real u.correctᶜ := by
    rw [messageOutput, map_measureReal_apply
      (measurable_fst.fst.prodMk (u.measurable_observed v a)) u.correct_measurable.compl]
    rfl
  rw [he, measureReal_compl u.correct_measurable, probReal_univ, sub_sub_cancel]

/-- Fano's inequality for the actual decoder and the complementary upper
bound, in total nats. Neither requires an injective encoder. -/
theorem information_bounds :
    (1 - u.error v a) * Real.log (Fintype.card u.M) - Real.log 2 ≤ u.messageInfo v a ∧
      u.messageInfo v a ≤ Real.log (Fintype.card u.M) := by
  rw [messageInfo_reference, ← u.success_eq v a]
  exact ⟨Fano.fano_lower_log_two _ u.correct_measurable u.correct_unique, Fano.fano_upper _⟩

theorem information_per_use (hn : 0 < n) :
    u.messageInfo v a / (n : ℝ) = row a u.input v.input true true / 2 := by
  rw [u.messageInfo_row v a hn]
  have hn' : 0 < (n : ℝ) := by positivity
  field_simp

theorem fano_sharp (hn : 0 < n) :
    u.rate * (1 - u.error v a) - Real.log 2 / (n : ℝ) ≤ row a u.input v.input true true / 2 := by
  rw [← u.information_per_use v a hn, rate, div_mul_eq_mul_div, ← sub_div, mul_comm _ (1 - _)]
  exact div_le_div_of_nonneg_right (u.information_bounds v a).1 (Nat.cast_nonneg _)

theorem fano (hn : 0 < n) :
    u.rate * (1 - u.error v a) - 1 / (n : ℝ) ≤ row a u.input v.input true true / 2 := by
  have h : Real.log 2 ≤ 1 := by
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact (sub_le_sub_left (div_le_div_of_nonneg_right h (Nat.cast_nonneg n)) _).trans
    (u.fano_sharp v a hn)

theorem row_le_rate (hn : 0 < n) :
    row a u.input v.input true true / 2 ≤ u.rate := by
  rw [← u.information_per_use v a hn]
  exact div_le_div_of_nonneg_right (u.information_bounds v a).2 (Nat.cast_nonneg _)

/-- The gap between code rate and information per use is controlled
by the individual decoder's error and one finite-length correction. -/
theorem information_gap (hn : 0 < n) :
    0 ≤ u.rate - u.messageInfo v a / (n : ℝ) ∧
    u.rate - u.messageInfo v a / (n : ℝ) ≤
      u.error v a * u.rate + Real.log 2 / (n : ℝ) := by
  rw [u.information_per_use v a hn]
  exact ⟨sub_nonneg.mpr (u.row_le_rate v a hn), by linarith only [u.fano_sharp v a hn]⟩

end Operational.User
end Letters
