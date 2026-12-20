import Letters.HeatInnovation
import Letters.HeatLaw
import Letters.WarmPair

/-! The two information tests on the same pair of labelled observations.
In the first test the right observation is heated. In the second one we
condition on that heated observation, then test the innovation on the
right against the heated score on the left. Traces and information are
totals over the letter. -/

noncomputable section

namespace Letters.HeatLaw

open MeasureTheory ProbabilityTheory Channel Real ScoreAxes
open scoped ENNReal RealInnerProductSpace

variable {n : ℕ} (u v : Sender n)
    (e : OrthonormalBasis (Fin n) ℝ (Space n)) (s r : Finset (Fin n))
    {t a R : ℝ}

/-- The test vector as a function of one labelled observation. -/
def testVector (a : ℝ) (z : u.W × Space n) := proj e s (u.score a z)

theorem measurable_testVector (a : ℝ) : Measurable (testVector u e s a) :=
  (proj e s).continuous.measurable.comp (u.measurable_score a)

private theorem test_energy {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {p : Ω → (u.W × u.I) × Space n} {Y : Ω → u.W × Space n}
    (hp : MeasurePreserving p μ u.law) (ha : 0 < a)
    (hY : ∀ w, Y w = u.obs a (p w).1 (p w).2) :
    MemLp (testVector u e s a ∘ Y) 2 μ ∧
      (∫ w, ‖testVector u e s a (Y w)‖ ^ 2 ∂μ) = ∑ i ∈ s, u.projected a (e i) := by
  rw [funext hY]
  refine ⟨(WarmPair.proj_memLp u e s ha).comp_measurePreserving hp, ?_⟩
  have hm := ((proj e s).continuous.measurable.comp (u.measurable_f a)).norm.pow_const (2 : ℕ)
  exact (hp.hasLaw.integral_comp hm.aestronglyMeasurable).trans
    (proj_energy e s u (u.memLp_f ha))

/-- Pair the heated score on the right with the original left noise
estimate. This pairing is used without conditioning. -/
def rightPair (t a : ℝ) : ℝ :=
  ∫ w, ⟪testVector v e r a (C u v t a w), √t • u.score t (S u v t w)⟫ ∂law u v

/-- Pair the heated score on the left with the original right noise
estimate. The innovation multiplies this pairing by √(1 - 1/a). -/
def leftPair (t a : ℝ) : ℝ :=
  ∫ w, ⟪testVector u e s a (U u v t a w), v.score 1 (T u v t w)⟫ ∂law u v

private theorem right_mean (ht : 0 < t) (a : ℝ) :
    (∫ w, ⟪testVector v e r a (C u v t a w),
      ((law u v)[G u v | MeasurableSpace.comap (S u v t) inferInstance]) w⟫ ∂law u v) =
      rightPair u v e r t a := by
  have h : (law u v)[G u v | MeasurableSpace.comap (S u v t) inferInstance] =ᵐ[law u v]
      fun w => √t • u.score t (S u v t w) := noise_mean u (measurePreserving_IG u v) ht
  apply integral_congr_ae
  filter_upwards [h] with w hw
  rw [hw]

/-- Conditional expectation of the right-hand innovation, including the
label, on the full joint law. -/
theorem conditional_mean (ht : 0 < t) (ht' : t ≤ 1) (ha : 2 ≤ a) :
    (law u v)[G₀ u v t a | MeasurableSpace.comap (T u v t) inferInstance ⊔
      MeasurableSpace.comap (C u v t a) inferInstance] =ᵐ[law u v]
      fun w => √(1 - 1 / a) • v.score 1 (T u v t w) - (√a)⁻¹ • N u v w := by
  have h := joint_noise_mean v (C := C u v t a) (measurePreserving_KJ u v ht ht')
    (measurePreserving_N u v) (indep_KJ_N u v ht ht') ha (fun _ => rfl)
  exact h

private theorem original_right_lp (ht : 0 < t) (ht' : t ≤ 1) :
    MemLp (fun w => v.score 1 (T u v t w)) 2 (law u v) := by
  simpa only [Function.comp_def, Sender.f, T] using
    (v.memLp_f one_pos).comp_measurePreserving (measurePreserving_KJ u v ht ht')

private theorem test_indep (t a : ℝ) :
    IndepFun (fun w => testVector u e s a (U u v t a w)) (N u v) (law u v) :=
  (indep_U_N u v t a).comp (measurable_testVector u e s a) measurable_id

private theorem left_mean (ht : 0 < t) (ht' : t ≤ 1) (ha : 2 ≤ a)
    (hf : MemLp (fun w => testVector u e s a (U u v t a w)) 2 (law u v)) :
    (∫ w, ⟪testVector u e s a (U u v t a w),
      ((law u v)[G₀ u v t a | MeasurableSpace.comap (T u v t) inferInstance ⊔
        MeasurableSpace.comap (C u v t a) inferInstance]) w⟫ ∂law u v) =
      √(1 - 1 / a) * leftPair u v e s t a := by
  unfold leftPair
  exact innovation_dot (l := √(1 - 1 / a)) (r := (√a)⁻¹) hf (original_right_lp u v ht ht')
    (measurePreserving_N u v).hasLaw (test_indep u v e s t a) (conditional_mean u v ht ht' ha)

/-- The two tests with arbitrary scalar multipliers. Both terms use
the same information budget, including when that budget is infinite. -/
theorem tests (ht : 0 < t) (ht' : t ≤ 1) (ha : 2 ≤ a) (c k : ℝ) :
    ENNReal.ofReal (c * rightPair u v e r t a - c ^ 2 * (∑ i ∈ r, v.projected a (e i)) / 2) +
      ENNReal.ofReal (k * (√(1 - 1 / a) * leftPair u v e s t a) -
        k ^ 2 * (∑ i ∈ s, u.projected a (e i)) / 2) ≤
    ScoreTest.info (law u v) (S u v t) (T u v t) := by
  have : Nonempty u.W := nonempty_of_isProbabilityMeasure u.r.dist
  have : Nonempty v.W := nonempty_of_isProbabilityMeasure v.r.dist
  have ha' : 0 < a := by linarith
  obtain ⟨hf, hx⟩ := test_energy u e s (measurePreserving_IP u v ht ht' ha) ha' (U_eq u v t ha)
  obtain ⟨hg, hy⟩ := test_energy v e r (measurePreserving_KQ u v ht ht' ha) ha' (C_eq u v t ha)
  have h₁ := scaled_test c hy (right_mean u v e r ht a)
  have h₂ := scaled_test k hx (left_mean u v e s ht ht' ha hf)
  rw [← h₁, ← h₂]
  exact ScoreTest.two_score_tests (C := C u v t a) (U := U u v t a)
    (measurable_S u v t) (measurable_T u v t)
    (measurable_N u v) (measurable_add v (a - 1)) rfl (indep_N u v t)
    (measurable_M u v) (measurable_add u (a - t)) rfl (indep_M u v t a)
    (measurable_G u v) (map_G u v) (measurable_G₀ u v t a) (map_G₀ u v ht ht' ha)
    (indep_G₀ u v ht ht' ha)
    (h := fun z => c • testVector v e r a z)
    (j := fun z => k • testVector u e s a z.2)
    ((measurable_testVector v e r a).const_smul c)
    (((measurable_testVector u e s a).comp measurable_snd).const_smul k)
    (hg.const_smul c) (hf.const_smul k)

private theorem correlation {t : ℝ} (ht : 0 < t) (ht' : t < 1) :
    0 < √(1 - t) ∧ √(1 - t) < 1 := by
  have hp := sub_pos.mpr ht'
  exact ⟨sqrt_pos.mpr hp, by nlinarith [sq_sqrt hp.le]⟩

/-- Pairing estimate for the unconditional test of the left noise. -/
theorem right_pairing (ht : 0 < t) (ht' : t < 1) (ha : 2 ≤ a)
    (hv : ∑ i ∈ r, v.projected a (e i) ≤ R)
    (hu : ∑ i ∈ r, (1 - u.projected 1 (e i)) ≤ R) :
    √(1 - t) * (∑ i ∈ r, v.projected a (e i)) - √(1 / t) * R / √a ≤
      rightPair u v e r t a := by
  obtain ⟨hρ, hρ'⟩ := correlation ht ht'
  have hp := WarmPair.pairing v u e r ht ht'.le le_rfl le_rfl ht'.le
    (by linarith : 1 ≤ a) hρ hρ' hv hu
  rw [sqrt_one, mul_one] at hp
  have h := integral_C_S u v ht ht'.le ha
    (F := fun y z => ⟪testVector v e r a y, √t • u.score t z⟫)
    (continuous_inner.measurable.comp (((measurable_testVector v e r a).comp measurable_fst).prodMk
      (((u.measurable_score t).comp measurable_snd).const_smul (√t))))
  exact hp.trans_eq h.symm

/-- Pairing estimate for the test conditioned on the heated right
observation, before the attenuation from the innovation. -/
theorem left_pairing (ht : 0 < t) (ht' : t < 1) (ha : 2 ≤ a)
    (hu : ∑ i ∈ s, u.projected a (e i) ≤ R)
    (hv : ∑ i ∈ s, (1 - v.projected 1 (e i)) ≤ R) :
    √(1 - t) * √t * (∑ i ∈ s, u.projected a (e i)) - √(1 / t) * R / √a ≤
      leftPair u v e s t a := by
  obtain ⟨hρ, hρ'⟩ := correlation ht ht'
  have hp := WarmPair.pairing u v e s ht le_rfl ht'.le ht'.le le_rfl
    (by linarith : 1 ≤ a) hρ hρ' hu hv
  simp only [sqrt_one, one_smul] at hp
  have h := integral_U_T u v ht ht'.le ha
    (F := fun y z => ⟪testVector u e s a y, v.score 1 z⟫)
    (continuous_inner.measurable.comp (((measurable_testVector u e s a).comp measurable_fst).prodMk
      ((v.measurable_score 1).comp measurable_snd)))
  exact hp.trans_eq h.symm

/-- The lower bound for one ordered experiment, in doubled nats.
The signals include their original gains and any reflection. The same
budget R controls each active trace and the opposite unit-variance
estimation error. The two sets of axes need not be complements. -/
theorem lower (ht : 0 < t) (ht' : t < 1) (ha : 2 ≤ a)
    (hu : ∑ i ∈ s, u.projected a (e i) ≤ R)
    (hv : ∑ i ∈ s, (1 - v.projected 1 (e i)) ≤ R)
    (hv' : ∑ i ∈ r, v.projected a (e i) ≤ R)
    (hu' : ∑ i ∈ r, (1 - u.projected 1 (e i)) ≤ R)
    (hi : ScoreTest.info (law u v) (S u v t) (T u v t) ≠ ∞) :
    (1 - t) * ((∑ i ∈ r, v.projected a (e i)) +
      t * (1 - 1 / a) * (∑ i ∈ s, u.projected a (e i))) ≤
      2 * (ScoreTest.info (law u v) (S u v t) (T u v t)).toReal +
        4 * (√(1 / t) * R / √a) := by
  have hR : 0 ≤ R := (Finset.sum_nonneg fun i _ => u.projected_nonneg a (e i)).trans hu
  exact gains ht ht'.le ha (by positivity)
    (right_pairing u v e r ht ht' ha hv' hu') (left_pairing u v e s ht ht' ha hu hv)
    hi (tests u v e s r ht ht'.le ha)

end Letters.HeatLaw
