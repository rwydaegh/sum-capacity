import Letters.Pilot
import Letters.RowCaps

/-! The additional information in the noisy pilot after the interference
has already been observed. The two observations use independent noises.
Subtracting a multiple of the first observation from the pilot removes
the signal, regardless of its power or the sign of the gain. -/

noncomputable section
namespace Letters.Pilot

open MeasureTheory ProbabilityTheory Smoothed Channel ScoreTest Real

variable {n : ℕ} {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X Y : Ω → Space n}
local notation "γ" => stdGaussian (Space n)

omit [IsProbabilityMeasure μ] in
private theorem entropy_fst (hX : Measurable X) :
    entropy (μ.prod γ) (fun w => X w.1) = entropy μ X := by
  change entropy (μ.prod γ) (X ∘ Prod.fst) = _
  unfold entropy
  rw [← GaussianChannel.density_map _ (hX.comp measurable_fst),
    ← GaussianChannel.density_map _ hX, ← Measure.map_map hX measurable_fst,
    measurePreserving_fst.map_eq]

private theorem pair_info (hX : Measurable X) (hY : Measurable Y)
    (hi : Integrable (fun w => ‖X w‖ ^ 2) μ) :
    entropy μ X - entropyGiven (μ.prod γ) (fun w => Y w.1 + w.2) (fun w => X w.1) =
      (info ((μ.prod γ).prod γ) (fun w => Y w.1.1 + w.1.2) (fun w => X w.1.1 + w.2)).toReal := by
  let L := fun w : Ω × Space n => Y w.1 + w.2
  have hL : Measurable L := (hY.comp measurable_fst).add measurable_snd
  have he : ((μ.prod γ).prod γ).map (fun w => Y w.1.1 + w.1.2) = (μ.prod γ).map L := by
    change ((μ.prod γ).prod γ).map (L ∘ Prod.fst) = _
    rw [← Measure.map_map hL measurable_fst, measurePreserving_fst.map_eq]
  rw [← entropy_fst (μ := μ) hX, info, he]
  exact entropy_sub_entropyGiven_eq_klDiv hL (hX.comp measurable_fst) (hi.comp_fst γ)

omit [IsProbabilityMeasure μ] in
private theorem info_preserving {A : Type} [MeasurableSpace A] {ν : Measure A}
    {f : Ω → A} (hf : MeasurePreserving f μ ν)
    {U V : A → Space n} (hu : Measurable U) (hv : Measurable V) :
    info μ (U ∘ f) (V ∘ f) = info ν U V := by
  unfold info
  change InformationTheory.klDiv (μ.map ((fun z => (U z, V z)) ∘ f)) _ = _
  rw [← Measure.map_map (hu.prodMk hv) hf.measurable,
    ← Measure.map_map hu hf.measurable, ← Measure.map_map hv hf.measurable, hf.map_eq]

/-- The entropy saved on either noisy signal by disclosing the other
one is the same mutual information. The signals themselves can depend
arbitrarily on a common sample. -/
theorem noisy_balance (hX : Measurable X) (hY : Measurable Y)
    (hi : Integrable (fun w => ‖X w‖ ^ 2) μ) (hj : Integrable (fun w => ‖Y w‖ ^ 2) μ) :
    entropy μ X - entropyGiven (μ.prod γ) (fun w => Y w.1 + w.2) (fun w => X w.1) =
      entropy μ Y - entropyGiven (μ.prod γ) (fun w => X w.1 + w.2) (fun w => Y w.1) := by
  have hf : MeasurePreserving (fun w : (Ω × Space n) × Space n => ((w.1.1, w.2), w.1.2))
      ((μ.prod γ).prod γ) ((μ.prod γ).prod γ) := by
    have h := measurePreserving_prodAssoc μ γ γ
    exact (h.symm MeasurableEquiv.prodAssoc).comp
      (((MeasurePreserving.id μ).prod Measure.measurePreserving_swap).comp h)
  have hu : Measurable (fun w : (Ω × Space n) × Space n => X w.1.1 + w.1.2) :=
    (hX.comp measurable_fst.fst).add measurable_fst.snd
  have hv : Measurable (fun w : (Ω × Space n) × Space n => Y w.1.1 + w.2) :=
    (hY.comp measurable_fst.fst).add measurable_snd
  rw [pair_info hX hY hi, pair_info hY hX hj, ← info_preserving hf hu hv]
  exact congrArg ENNReal.toReal (info_comm (hv.comp hf.measurable) (hu.comp hf.measurable))

/-- Conditional on the original observation, removing its scaled value
from the pilot leaves a signal that is just scaled, reflected noise. -/
private theorem pilot_conditional (hX : Measurable X) {t : ℝ} (ht : 0 ≤ t) :
    noise n ≤ entropyGiven (μ.prod γ) (fun w => X w.1 + w.2) (fun w => √t • X w.1) ∧
    entropyGiven (μ.prod γ) (fun w => X w.1 + w.2) (fun w => √t • X w.1) ≤
      noise n + (n : ℝ) / 2 * log (1 + t) := by
  let L := fun w : Ω × Space n => X w.1 + w.2
  let Z := fun w : Ω × Space n => √t • (-w.2)
  have hL : Measurable L := (hX.comp measurable_fst).add measurable_snd
  have hZ : Measurable Z := measurable_snd.neg.const_smul (√t)
  have hn : MeasurePreserving (fun z : Space n => -z) γ γ :=
    ⟨measurable_id.neg, stdGaussian_map (LinearIsometryEquiv.neg ℝ)⟩
  have hr : MeasurePreserving (fun w : Ω × Space n => -w.2) (μ.prod γ) γ :=
    hn.comp measurePreserving_snd
  have hi : Integrable (fun w => ‖Z w‖ ^ 2) (μ.prod γ) :=
    (((IsGaussian.memLp_two_id (μ := γ)).comp_measurePreserving hr).const_smul (√t)).norm.integrable_sq
  have hz : (μ.prod γ).map Z = (γ).map (fun x => √t • x) := by
    change (μ.prod γ).map ((fun x => √t • x) ∘ (fun w => -w.2)) = _
    rw [← Measure.map_map (show Measurable (fun x : Space n => √t • x) by fun_prop) hr.measurable, hr.map_eq]
  have he : entropyGiven (μ.prod γ) L (fun w => √t • X w.1) = entropyGiven (μ.prod γ) L Z := by
    refine Eq.trans ?_ (entropyGiven_translate (μ := μ.prod γ) hL hZ
      (measurable_id.const_smul (√t)))
    congr 1
    funext w
    simp only [Pi.smul_apply, id_eq, Z, L, smul_neg, smul_add]
    abel
  rw [he]
  refine ⟨noise_le_entropyGiven hL hZ hi, (entropyGiven_le_entropy hL hZ hi).trans_eq ?_⟩
  simpa only [Space, finrank_euclideanSpace_fin, noise] using
    GaussianChannel.entropy_gaussian hZ ht hz

/-- The extra information in the pilot after observing the interference,
in doubled nats per channel use, lies between zero and log (1 + t). -/
theorem observed (u : Operational.User n) (b : ℝ) {t : ℝ} (ht : 0 < t) (hn : 0 < n) :
    let μ := Fano.uniform u.M
    let ν := μ.prod γ
    let X := fun i => b • u.X i
    let D := fun p : u.M × Space n => √t • X p.1 + p.2
    let e := 2 / (n : ℝ) * (entropyGiven ν D (fun p => X p.1) - entropy μ X +
      (entropy μ (fun i => √t • X i) - noise n))
    0 ≤ e ∧ e ≤ log (1 + t) := by
  let μ := Fano.uniform u.M
  let X := fun i => b • u.X i
  have hx : Measurable X := measurable_of_finite _
  have hy : Measurable (fun i => √t • X i) := hx.const_smul (√t)
  have he := noisy_balance (μ := μ) hx hy Integrable.of_finite Integrable.of_finite
  obtain ⟨ha, hb⟩ := pilot_conditional (μ := μ) hx ht.le
  dsimp only
  have hscale : 0 ≤ 2 / (n : ℝ) := by positivity
  constructor
  · exact mul_nonneg hscale (by linarith only [he, ha])
  · refine (mul_le_mul_of_nonneg_left (show _ ≤ (n : ℝ) / 2 * log (1 + t) from
      by linarith only [he, hb]) hscale).trans_eq ?_
    field_simp

end Letters.Pilot
