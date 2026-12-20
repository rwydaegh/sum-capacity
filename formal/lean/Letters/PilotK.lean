import Letters.Pilot

/-! The common rate is the information in a pilot observation, in doubled
units per coordinate. A message determines its codeword, even when several
messages share the same codeword. -/

noncomputable section

namespace Letters.Pilot

open MeasureTheory ProbabilityTheory InformationTheory Channel Smoothed Real
open scoped ENNReal

variable {n : ℕ} (u : Operational.User n) (b t : ℝ)

/-- The noisy pilot uses the outgoing cross coefficient. -/
def K :=
  2 / (n : ℝ) * (entropy (Fano.uniform u.M) (fun i => √t • (b • u.X i)) - noise n)

private theorem known_word (X : u.M → Space n) :
    entropyGiven (Fano.uniform u.M) id X = noise n := by
  have he := entropyGiven_translate (μ := Fano.uniform u.M) (L := id)
    (X := fun _ => (0 : Space n)) measurable_id measurable_const (measurable_of_finite X)
  simp only [id_eq, zero_add] at he
  rw [he, entropyGiven_zero _ measurable_id]
  simp [noise, entropy, density]

/-- Joint law of the uniform message and its pilot observation. -/
def pilotPair : Measure (u.M × Space n) :=
  ((Fano.uniform u.M).prod (stdGaussian (Space n))).map
    (fun w => (w.1, √t • (b • u.X w.1) + w.2))

private theorem measurable_observation :
    Measurable (fun w : u.M × Space n => √t • (b • u.X w.1) + w.2) :=
  ((measurable_of_finite (fun i => √t • (b • u.X i))).comp measurable_fst).add measurable_snd

instance pilotPair_probability : IsProbabilityMeasure (pilotPair u b t) :=
  (Measure.isProbabilityMeasure_map_iff
    (measurable_fst.prodMk (measurable_observation u b t)).aemeasurable).mpr inferInstance

theorem K_kl :
    let J := pilotPair u b t
    klDiv J (Fano.reference J) ≠ ∞ ∧
      K u b t = 2 / (n : ℝ) * (klDiv J (Fano.reference J)).toReal := by
  intro J
  let X := fun i => √t • (b • u.X i)
  have he := labelled_klDiv (μ := Fano.uniform u.M) measurable_id
    (measurable_of_finite X) Integrable.of_finite
  dsimp only [id_eq] at he
  rw [Measure.map_id, known_word u] at he
  refine ⟨Fano.fano_ne_top J, ?_⟩
  have hs : J.snd = ((Fano.uniform u.M).prod (stdGaussian (Space n))).map
      (fun w => X w.1 + w.2) :=
    Measure.snd_map_prodMk measurable_fst (measurable_observation u b t)
  rw [Fano.reference, hs]
  exact congrArg (2 / (n : ℝ) * ·) he.2.symm

theorem K_info :
    let μ := (Fano.uniform u.M).prod (stdGaussian (Space n))
    let D := fun w : u.M × Space n => √t • (b • u.X w.1) + w.2
    ScoreTest.info μ Prod.fst D ≠ ∞ ∧
      K u b t = 2 / (n : ℝ) * (ScoreTest.info μ Prod.fst D).toReal := by
  intro μ D
  have he : ScoreTest.info μ Prod.fst D =
      klDiv (pilotPair u b t) (Fano.reference (pilotPair u b t)) := by
    have hs : (pilotPair u b t).snd = μ.map D :=
      Measure.snd_map_prodMk measurable_fst (measurable_observation u b t)
    have hf : μ.map Prod.fst = Fano.uniform u.M := measurePreserving_fst.map_eq
    rw [ScoreTest.info, hf, Fano.reference, hs]
    rfl
  rw [he]
  exact K_kl u b t

/-- Neither the common rate nor the remaining private rate can be negative. -/
theorem K_bounds (hn : 0 < n) :
    0 ≤ K u b t ∧ K u b t ≤ 2 * u.rate := by
  have hn' : 0 < (n : ℝ) := by positivity
  rw [(K_kl u b t).2]
  constructor
  · positivity
  · refine (mul_le_mul_of_nonneg_left (Fano.fano_upper (pilotPair u b t))
      (show 0 ≤ 2 / (n : ℝ) by positivity)).trans_eq ?_
    unfold Operational.User.rate
    ring

end Letters.Pilot
