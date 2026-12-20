import Letters.PilotK
import Letters.PilotParts
import Letters.ChannelValid
import Letters.PilotObserved
import Letters.PilotRows

/-! Give each user a noisy observation of its own codeword as a common
label. The receiver can use the other label for free. Conditioning on
the desired user's label costs at most its information about the message. -/

noncomputable section

namespace Letters.Pilot

open MeasureTheory ProbabilityTheory InformationTheory Channel Smoothed Operational Real
open scoped ENNReal

variable {n : ℕ}

section Processing

variable {Ω Γ U V I : Type} [MeasurableSpace Ω] [MeasurableSpace Γ]
    [MeasurableSpace U] [MeasurableSpace V] [MeasurableSpace I]
    {μ : Measure Ω} {ν : Measure Γ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
private theorem pull_info {T : Γ → Ω} (ht : MeasurePreserving T ν μ)
    {A : Ω → U} {B : Ω → V} (ha : Measurable A) (hb : Measurable B) :
    ScoreTest.info ν (A ∘ T) (B ∘ T) = ScoreTest.info μ A B := by
  have he : ν.map (fun ω => ((A ∘ T) ω, (B ∘ T) ω)) = μ.map (fun ω => (A ω, B ω)) :=
    (Measure.map_map (ha.prodMk hb) ht.measurable).symm.trans (by rw [ht.map_eq])
  rw [ScoreTest.info, ScoreTest.info, he, ← Measure.map_map ha ht.measurable,
    ← Measure.map_map hb ht.measurable, ht.map_eq]

/-- The extra observation is obtained from the desired message by adding
the other sample and an independent Gaussian, then applying a measurable
map. No reconstruction of the desired message is needed. -/
private theorem pilot_processing {J : Ω → U} {A : Ω → I} {S : Γ → V}
    {X : I × Γ → Space n} (hj : Measurable J) (ha : Measurable A)
    (hs : Measurable S) (hx : Measurable X) :
    ScoreTest.info ((μ.prod ν).prod (stdGaussian (Space n))) (fun w => J w.1.1)
      (fun w => (S w.1.2, X (A w.1.1, w.1.2) + w.2)) ≤ ScoreTest.info μ A J := by
  let γ := stdGaussian (Space n)
  let f := fun w : I × Γ × Space n => (S w.2.1, X (w.1, w.2.1) + w.2.2)
  have hf : Measurable f := (hs.comp measurable_snd.fst).prodMk
    ((hx.comp (measurable_fst.prodMk measurable_snd.fst)).add measurable_snd.snd)
  have hi : IndepFun (fun w : Ω × Γ × Space n => (J w.1, A w.1)) Prod.snd
      (μ.prod (ν.prod γ)) := indepFun_prod (hj.prodMk ha) measurable_id
  have he := ScoreTest.info_noise (hj.comp measurable_fst) (ha.comp measurable_fst)
    measurable_snd hi hf
  have hl := pull_info (measurePreserving_prodAssoc μ ν γ)
    (hj.comp measurable_fst) (hf.comp ((ha.comp measurable_fst).prodMk measurable_snd))
  have hr := pull_info (measurePreserving_fst (μ := μ) (ν := ν.prod γ)) hj ha
  exact hl.trans_le (he.trans_eq (hr.trans (ScoreTest.info_comm hj ha)))

private theorem labelled_information {J : Ω → U} {S : Ω → V} {X : Ω → Space n}
    (hj : Measurable J) (hs : Measurable S) (hx : Measurable X)
    (hi : Integrable (fun ω => ‖X ω‖ ^ 2) μ) (hind : IndepFun J S μ) :
    entropyGiven μ S X - entropyGiven μ (fun ω => (J ω, S ω)) X =
      (ScoreTest.info (μ.prod (stdGaussian (Space n))) (fun w => J w.1)
        (fun w => (S w.1, X w.1 + w.2))).toReal := by
  let γ := stdGaussian (Space n)
  let ρ := μ.prod γ
  have hy : Measurable (fun w : Ω × Space n => X w.1 + w.2) :=
    (hx.comp measurable_fst).add measurable_snd
  have hp : IsProbabilityMeasure (μ.map J) :=
    (Measure.isProbabilityMeasure_map_iff hj.aemeasurable).mpr inferInstance
  have hl : ρ.map (J ∘ Prod.fst) = μ.map J := by
    rw [← Measure.map_map hj measurable_fst, measurePreserving_fst.map_eq]
  have he : ρ.map (fun z => (J z.1, S z.1)) = (μ.map J).prod (ρ.map (S ∘ Prod.fst)) := by
    change ρ.map ((fun ω => (J ω, S ω)) ∘ Prod.fst) = _
    rw [← Measure.map_map (hj.prodMk hs) measurable_fst, ← Measure.map_map hs measurable_fst,
      measurePreserving_fst.map_eq]
    exact hind.map_prod_eq_prod_map_map hj.aemeasurable hs.aemeasurable
  have h := information_index ρ (hs.comp measurable_fst) (hj.comp measurable_fst) hy he
  refine (information_eq (hj.prodMk hs) hx hi measurable_snd).2.symm.trans ?_
  refine (congrArg ENNReal.toReal h).trans ?_
  unfold ScoreTest.info
  rw [← hl]
  rfl

/-- Revealing J costs at most its information about A, even if the
decoder already knows the independent label S. -/
theorem pilot_cost {J : Ω → U} {A : Ω → I} {S : Γ → V}
    {X : I × Γ → Space n} (hj : Measurable J) (ha : Measurable A)
    (hs : Measurable S) (hx : Measurable X)
    (hi : Integrable (fun w => ‖X (A w.1, w.2)‖ ^ 2) (μ.prod ν))
    (hf : ScoreTest.info μ A J ≠ ∞) :
    entropyGiven (μ.prod ν) (fun w => S w.2) (fun w => X (A w.1, w.2)) -
      entropyGiven (μ.prod ν) (fun w => (J w.1, S w.2)) (fun w => X (A w.1, w.2)) ≤
      (ScoreTest.info μ A J).toReal := by
  exact (labelled_information (hj.comp measurable_fst) (hs.comp measurable_snd)
    (hx.comp ((ha.comp measurable_fst).prodMk measurable_snd)) hi
    (indepFun_prod hj hs)).trans_le
      (ENNReal.toReal_mono hf (pilot_processing hj ha hs hx))

end Processing

section Direct

private theorem pull_entropy {Ω Γ : Type} [MeasurableSpace Ω] [MeasurableSpace Γ]
    {μ : Measure Ω} {ν : Measure Γ} {T : Γ → Ω} {X : Ω → Space n}
    (ht : MeasurePreserving T ν μ) (hx : Measurable X) :
    entropy ν (X ∘ T) = entropy μ X := by
  unfold entropy
  rw [← GaussianChannel.density_map ν (hx.comp ht.measurable),
    ← Measure.map_map hx ht.measurable, ht.map_eq, GaussianChannel.density_map μ hx]

private def direct (a : ℝ) (x y : Input n) :=
  entropy (x.μ.prod y.μ) (fun w => x.X w.1 + a • y.X w.2) -
    entropy y.μ (fun w => a • y.X w)

private theorem known_sample (a : ℝ) (x y : Input n) :
    entropyGiven (x.μ.prod y.μ) Prod.fst (fun w => x.X w.1 + a • y.X w.2) =
      entropy y.μ (fun w => a • y.X w) := by
  let μ := x.μ.prod y.μ
  let Z := fun w : x.Ω × y.Ω => a • y.X w.2
  let X := fun w : x.Ω × y.Ω => x.X w.1 + Z w
  have hz : Measurable Z := (y.measurable_X.const_smul a).comp measurable_snd
  have hi : IndepFun Prod.fst Z μ := indepFun_prod measurable_id (y.measurable_X.const_smul a)
  have he : entropyGiven μ Prod.fst X = entropy y.μ (fun w => a • y.X w) := by
    have hc : X = fun w => Z w + x.X w.1 := funext fun _ => add_comm _ _
    rw [hc, entropyGiven_translate measurable_fst hz x.measurable_X,
      GaussianChannel.entropyGiven_indep measurable_fst hz hi.symm]
    have hp := pull_entropy (measurePreserving_snd (μ := x.μ) (ν := y.μ))
      (y.measurable_X.const_smul a)
    exact hp
  exact he

/-- The receiver can use the opposite label as a further observation.
It is independent of the desired user's entire sample. -/
private theorem direct_le (a : ℝ) (x y : Input n) :
    direct a x y ≤ output a x y false true - Channel.residual a x y := by
  let μ := x.μ.prod y.μ
  let S := fun w : x.Ω × y.Ω => y.label w.2
  let Z := fun w : x.Ω × y.Ω => a • y.X w.2
  let X := fun w : x.Ω × y.Ω => x.X w.1 + Z w
  have hs : Measurable S := y.measurable_label.comp measurable_snd
  have hz : Measurable Z := (y.measurable_X.const_smul a).comp measurable_snd
  have hx : Measurable X := (x.measurable_X.comp measurable_fst).add hz
  have hj : IndepFun Prod.fst S μ := indepFun_prod measurable_id y.measurable_label
  have h := independent_labels (J := Prod.fst) (μ := μ) hx (signal_energy a x y)
    measurable_fst hs hj
  have hd := after_decoding a x y (A := id) (f := x.X) measurable_id x.measurable_X rfl
  calc
    _ = entropy μ X - entropyGiven μ Prod.fst X :=
      congrArg (entropy μ X - ·) (known_sample a x y).symm
    _ ≤ entropyGiven μ S X - entropyGiven μ (fun w => (w.1, S w)) X := h
    _ = _ := congrArg (entropyGiven μ S X - ·) hd

end Direct

variable (u v : User n) (a b t : ℝ)

/-- The original codeword with the noisy pilot as its common label. -/
def pilot_input (u : User n) (b t : ℝ) : Input n where
  Ω := u.M × Space n
  μ := pilotLaw u
  W := Space n
  label := reading u b t
  X := u.X ∘ Prod.fst
  measurable_label := measurable_reading u b t
  measurable_X := (measurable_of_finite u.X).comp measurable_fst
  energy := u.input.energy.comp_fst (stdGaussian (Space n))

/-- The extra information in the opposite pilot after the noisy
interfering word has been observed. -/
def extra (u : User n) (b t : ℝ) :=
  2 / (n : ℝ) * (entropyGiven (pilotLaw u) (reading u b t) (fun w => b • u.X w.1) -
    entropy (Fano.uniform u.M) (fun i => b • u.X i) +
    (entropy (Fano.uniform u.M) (fun i => √t • (b • u.X i)) - noise n))

private theorem original_info :
    direct a (pilot_input u b t) (pilot_input v a t) = u.messageInfo v a := by
  have h₁ : MeasurePreserving (Prod.map Prod.fst Prod.fst)
      ((pilotLaw u).prod (pilotLaw v)) (u.messages v) :=
    measurePreserving_fst.prod measurePreserving_fst
  have h₂ : MeasurePreserving Prod.fst (pilotLaw v) (Fano.uniform v.M) := measurePreserving_fst
  have he : output a u.input v.input true true = entropy (u.messages v) (u.signal v a) :=
    GaussianChannel.entropyGiven_indep (μ := u.messages v) (L := fun _ => ((), ()))
      measurable_const (u.measurable_signal v a) (indepFun_const_right _ ((), ()))
  have hr : Channel.residual a u.input v.input =
      entropy (Fano.uniform v.M) (fun i => a • v.X i) := by
    rw [residual_eq]
    exact GaussianChannel.entropyGiven_indep (μ := Fano.uniform v.M) (L := fun _ => ())
      measurable_const (measurable_of_finite (fun i => a • v.X i)) (indepFun_const_right _ ())
  rw [u.messageInfo_eq v a, he, hr]
  have hw := pull_entropy h₁ (u.measurable_signal v a)
  have hz := pull_entropy h₂ (measurable_of_finite (fun i => a • v.X i))
  exact congrArg₂ (· - ·) hw hz

theorem direct_bound :
    2 * (u.messageInfo v a / (n : ℝ)) ≤
      row a (pilot_input u b t) (pilot_input v a t) false true := by
  rw [← original_info u v a b t, row, ← mul_div_assoc, ← div_mul_eq_mul_div]
  exact mul_le_mul_of_nonneg_left (direct_le _ _ _) (by positivity)

theorem pilot_bound :
    row a (pilot_input u b t) (pilot_input v a t) false true ≤
      row a (pilot_input u b t) (pilot_input v a t) true true + K u b t := by
  let X := fun w : u.M × v.M × Space n => u.X w.1 + a • v.X w.2.1
  have hx : Measurable X := ((measurable_of_finite u.X).comp measurable_fst).add
    (((measurable_of_finite v.X).comp measurable_snd.fst).const_smul a)
  have hk := K_info u b t
  have h := pilot_cost (μ := pilotLaw u) (ν := pilotLaw v)
    (measurable_reading u b t) measurable_fst (measurable_reading v a t) hx
    (signal_energy a (pilot_input u b t) (pilot_input v a t)) hk.1
  rw [hk.2, ← sub_le_iff_le_add', row, row, ← mul_sub, sub_sub_sub_cancel_right]
  exact mul_le_mul_of_nonneg_left h (by positivity)

theorem pilot_bound_without_other :
    row a (pilot_input u b t) (pilot_input v a t) false false ≤
      row a (pilot_input u b t) (pilot_input v a t) true false + K u b t := by
  have h := (row_bounds a (pilot_input u b t) (pilot_input v a t)).2.2
  linarith only [h, pilot_bound u v a b t]

theorem crossed :
    row a (pilot_input u b t) (pilot_input v a t) false false =
      2 * (u.messageInfo v a / (n : ℝ)) + K v a t - extra v a t := by
  let x := pilot_input u b t
  let y := pilot_input v a t
  let X := fun w : x.Ω × y.Ω => x.X w.1 + a • y.X w.2
  have hx : Measurable X := (x.measurable_X.comp measurable_fst).add
    ((y.measurable_X.comp measurable_snd).const_smul a)
  have ho : output a x y false false = entropy (x.μ.prod y.μ) X :=
    trivial_label hx (signal_energy a x y)
  have hr := pull_entropy (measurePreserving_fst (μ := Fano.uniform v.M)
      (ν := stdGaussian (Space n))) (measurable_of_finite (fun i => a • v.X i))
  rw [← original_info u v a b t]
  change row a x y false false = 2 * (direct a x y / (n : ℝ)) + K v a t - extra v a t
  have hz : entropy y.μ (fun w => a • y.X w) =
      entropy (Fano.uniform v.M) (fun i => a • v.X i) := hr
  rw [row, ho, residual_eq, direct, hz]
  unfold X K extra
  simp only [x, y, pilot_input, Function.comp_apply]
  ring

/-- Before smoothing, both common rates and both private remainders
are nonnegative. At this receiver, only the code error and the opposite
pilot's extra information enter the four decoding estimates. -/
theorem rates (u v : User n) (a b : ℝ) {t : ℝ} (ht : 0 < t) (hn : 0 < n)
    (hf : 2 * u.rate ≤ 2 * (u.messageInfo v a / (n : ℝ)) + t) :
    ∃ I e, Approximation.Pilot
      (Approximation.first (rows a b (pilot_input u b t) (pilot_input v a t)))
      (2 * u.rate) (K u b t) (K v a t) I e t ∧ e ≤ log (1 + t) := by
  obtain ⟨hk, hk'⟩ := K_bounds u b t hn
  have he : 0 ≤ extra v a t ∧ extra v a t ≤ log (1 + t) := observed v a ht hn
  exact ⟨_, _, ⟨hk, hk', he.1, hf, direct_bound u v a b t, pilot_bound u v a b t,
    pilot_bound_without_other u v a b t, crossed u v a b t⟩, he.2⟩

theorem raw_input (u : User n) {P : ℝ} (hP : 0 ≤ P) (hu : u.energy P) (b t : ℝ) :
    (parts u P b t).raw (√P) (b * √P) = pilot_input u b t := by
  unfold Parts.raw pilot_input
  congr 1
  exact funext (parts_recover u hP hu b t)

/-- The rate estimates applied to the unsmoothed profiles at the
physical coefficients, including zero powers. -/
theorem raw_rates (u v : User n) (a b : ℝ) {P Q t : ℝ}
    (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hu : u.energy P) (hv : v.energy Q)
    (ht : 0 < t) (hn : 0 < n)
    (hf : 2 * u.rate ≤ 2 * (u.messageInfo v a / (n : ℝ)) + t) :
    ∃ I e, Approximation.Pilot
      (Approximation.first (rows a b ((parts u P b t).raw (√P) (b * √P))
        ((parts v Q a t).raw (√Q) (a * √Q))))
      (2 * u.rate) (K u b t) (K v a t) I e t ∧ e ≤ log (1 + t) := by
  rw [raw_input u hP hu, raw_input v hQ hv]
  exact rates u v a b ht hn hf

end Letters.Pilot
