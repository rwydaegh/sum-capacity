import Letters.SenderRegression
import Letters.ScoreTest
import Letters.SharedNoise

/-! Upper bound on the correlation between the two receiver scores.
The same pair of labelled observations gives two score tests. Project
the first score for one test and the second score for the other. The
identity for complementary projections adds their inner products back
to the full correlation. -/

noncomputable section

namespace Letters.ScoreTest

open MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {Ω Θ A B : Type*} [MeasurableSpace Ω] [MeasurableSpace Θ]
    [mA : MeasurableSpace A] [mB : MeasurableSpace B]
    {μ : Measure Ω} {ν : Measure Θ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

/-- Pull a noise estimate back to a coupling. The observation and noise
must both be pulled back by the same measure-preserving map. -/
theorem pullback_mean {p : Θ → Ω} (hp : MeasurePreserving p ν μ)
    {S : Ω → A} {G : Ω → E} (hS : Measurable S) (hG : Measurable G)
    (hi : Integrable G μ) :
    (μ[G | mA.comap S]) ∘ p =ᵐ[ν] ν[G ∘ p | mA.comap (S ∘ p)] := by
  have hi' : Integrable (G ∘ p) ν := by
    refine (integrable_map_measure hG.aestronglyMeasurable hp.measurable.aemeasurable).mp ?_
    rwa [hp.map_eq]
  have hm := condDistrib_map (ν := ν) (f := p) (X := S) (Y := G)
    hS.aemeasurable hG.aemeasurable hp.measurable.aemeasurable
  simp only [hp.map_eq] at hm
  have ht := hp.quasiMeasurePreserving.ae (condExp_ae_eq_integral_condDistrib' hS hi)
  refine Filter.EventuallyEq.trans ?_ (condExp_ae_eq_integral_condDistrib' (hS.comp hp.measurable) hi').symm
  filter_upwards [ht, ae_of_ae_map (hS.comp hp.measurable).aemeasurable hm] with w hw hw'
  change (μ[G | mA.comap S]) (p w) = _
  rw [hw]
  exact congrArg (fun m => ∫ z : E, z ∂m) hw'

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [IsProbabilityMeasure μ] in
private theorem dot_integrable {F H : Ω → E} (hf : MemLp F 2 μ) (hh : MemLp H 2 μ) :
    Integrable (fun w => ⟪F w, H w⟫) μ :=
  (hf.norm.integrable_mul hh.norm).mono'
    (hf.aestronglyMeasurable.inner hh.aestronglyMeasurable)
    (ae_of_all _ fun _ => norm_inner_le_norm _ _)

variable {S : Ω → A} {T : Ω → B} {G H : Ω → E} {f : A → E} {g : B → E}

private theorem projected_test (hS : Measurable S) (hT : Measurable T)
    (hH : Measurable H) (hl : μ.map H = stdGaussian E)
    (hf : Measurable f) (hf₂ : MemLp (f ∘ S) 2 μ)
    (hg : g ∘ T =ᵐ[μ] μ[H | mB.comap T])
    (P : E →L[ℝ] E) (hi : info μ T S ≠ ∞) :
    (∫ w, ⟪P (f (S w)), g (T w)⟫ ∂μ) ≤
      Real.sqrt (2 * (info μ T S).toReal) *
      Real.sqrt (∫ w, ‖P (f (S w))‖ ^ 2 ∂μ) := by
  have hc := score_correlation hT hS hH hl (P.continuous.measurable.comp hf)
    (hf₂.continuousLinearMap_comp P) hi
  refine le_trans ?_ ((le_abs_self _).trans hc)
  apply le_of_eq
  apply integral_congr_ae
  filter_upwards [hg] with w hw using congrArg (fun z => ⟪P (f (S w)), z⟫) hw

/-- Two complementary tests. Only the marginal Gaussian laws of the two
noises are required. The information is between the full observations. -/
theorem complementary_tests (hS : Measurable S) (hT : Measurable T)
    (hG : Measurable G) (hlG : μ.map G = stdGaussian E)
    (hH : Measurable H) (hlH : μ.map H = stdGaussian E)
    (hf : Measurable f) (hg : Measurable g)
    (hf₂ : MemLp (f ∘ S) 2 μ) (hg₂ : MemLp (g ∘ T) 2 μ)
    (hfg : f ∘ S =ᵐ[μ] μ[G | mA.comap S]) (hgh : g ∘ T =ᵐ[μ] μ[H | mB.comap T])
    (P Q : E →L[ℝ] E) (hp : ∀ x y, ⟪P x, y⟫ + ⟪Q y, x⟫ = ⟪x, y⟫)
    (hi : info μ S T ≠ ∞) :
    (∫ w, ⟪f (S w), g (T w)⟫ ∂μ) ≤
      Real.sqrt (2 * (info μ S T).toReal) *
        (Real.sqrt (∫ w, ‖P (f (S w))‖ ^ 2 ∂μ) +
          Real.sqrt (∫ w, ‖Q (g (T w))‖ ^ 2 ∂μ)) := by
  have hsymm := info_comm (μ := μ) hT hS
  have h₁ := projected_test hS hT hH hlH hf hf₂ hgh P (hsymm ▸ hi)
  have h₂ := projected_test hT hS hG hlG hg hg₂ hfg Q hi
  rw [hsymm] at h₁
  rw [mul_add]
  refine le_trans (le_of_eq ?_) (add_le_add h₁ h₂)
  have h₃ : Integrable (fun w => ⟪P (f (S w)), g (T w)⟫) μ :=
    dot_integrable (hf₂.continuousLinearMap_comp P) hg₂
  have h₄ : Integrable (fun w => ⟪Q (g (T w)), f (S w)⟫) μ :=
    dot_integrable (hg₂.continuousLinearMap_comp Q) hf₂
  rw [← integral_add h₃ h₄]
  exact integral_congr_ae (ae_of_all _ fun _ => (hp _ _).symm)

/-- Keep the dimension explicit so that both integrals and KL can use
ordinary units and the final bound is normalized only once. -/
theorem normalize_tests {a b d R m : ℝ} {I : ℝ≥0∞}
    (hm : 0 ≤ m) (hd : 0 ≤ d) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hi : I ≤ ENNReal.ofReal (m * d / 2)) (hr : a + b ≤ m * R) :
    Real.sqrt (2 * I.toReal) * (Real.sqrt a + Real.sqrt b) ≤ m * Real.sqrt (2 * d * R) := by
  have hk := ENNReal.toReal_mono ENNReal.ofReal_ne_top hi
  rw [ENNReal.toReal_ofReal (by positivity)] at hk
  have hc : Real.sqrt a + Real.sqrt b ≤ Real.sqrt (2 * (m * R)) := by
    apply Real.le_sqrt_of_sq_le
    refine add_sq_le.trans ?_
    rw [Real.sq_sqrt ha, Real.sq_sqrt hb]
    exact mul_le_mul_of_nonneg_left hr (by norm_num)
  refine le_trans (mul_le_mul (Real.sqrt_le_sqrt (show 2 * I.toReal ≤ m * d by linarith))
    hc (by positivity) (by positivity)) ?_
  rw [← Real.sqrt_mul (by positivity), show m * d * (2 * (m * R)) = m ^ 2 * (2 * d * R) by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hm]

end Letters.ScoreTest

namespace Letters.Sender

open MeasureTheory ProbabilityTheory Channel
open scoped ENNReal RealInnerProductSpace

variable {n : ℕ} (u v : Sender n)

def unitInfo (ρ : ℝ) : ℝ≥0∞ :=
  ScoreTest.info (SharedNoise.law u v) (SharedNoise.first u v) (SharedNoise.second u v ρ)

/-- The first individual score experiment inside the common experiment. -/
theorem first_sample :
    MeasurePreserving (fun w : SharedNoise.Sample u v => (w.1.1, w.2.1))
      (SharedNoise.law u v) u.law :=
  measurePreserving_fst.prod measurePreserving_fst

/-- The second experiment has the same individual law after rotating
the two standard Gaussian draws. -/
theorem second_sample {ρ : ℝ} (h : ρ ^ 2 ≤ 1) :
    MeasurePreserving (fun w : SharedNoise.Sample u v => (w.1.2, SharedNoise.correlated ρ w.2))
      (SharedNoise.law u v) v.law :=
  measurePreserving_snd.prod ((SharedNoise.correlated_law h).measurePreserving
    (SharedNoise.measurable_correlated ρ))

section Marginal

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {p : Ω → (u.W × u.I) × Space n}

omit [IsProbabilityMeasure μ] in
private theorem noise_law (hp : MeasurePreserving p μ u.law) :
    μ.map (fun w => (p w).2) = stdGaussian (Space n) :=
  (measurePreserving_snd.comp hp).map_eq

omit [IsProbabilityMeasure μ] in
private theorem projected_energy (hp : MeasurePreserving p μ u.law)
    (P : Space n →L[ℝ] Space n) :
    (∫ w, ‖P (u.score 1 (u.obs 1 (p w).1 (p w).2))‖ ^ 2 ∂μ) =
      ∫ z, ‖P (u.f 1 z.1 z.2)‖ ^ 2 ∂u.law := by
  have hm := (P.continuous.measurable.comp (u.measurable_f 1)).norm.pow_const (2 : ℕ)
  have he := integral_map (μ := μ) hp.measurable.aemeasurable hm.aestronglyMeasurable
  rw [hp.map_eq] at he
  simpa only [Function.comp_def, f] using he.symm

private theorem lifted_score (hp : MeasurePreserving p μ u.law) :
    (u.score 1) ∘ (fun w => u.obs 1 (p w).1 (p w).2) =ᵐ[μ]
      μ[fun w => (p w).2 |
        MeasurableSpace.comap (fun w => u.obs 1 (p w).1 (p w).2) inferInstance] := by
  have hu := u.f_condExp one_pos
  simp only [Real.sqrt_one, inv_one, one_smul] at hu
  have hi : Integrable Prod.snd u.law := u.memLp_noise.integrable (by norm_num)
  exact Filter.EventuallyEq.trans (hp.quasiMeasurePreserving.ae hu)
    (ScoreTest.pullback_mean hp (u.measurable_obs 1) measurable_snd hi)


omit [IsProbabilityMeasure μ] in
private theorem lifted_mem (hp : MeasurePreserving p μ u.law) :
    MemLp (u.score 1 ∘ (fun w => u.obs 1 (p w).1 (p w).2)) 2 μ := by
  simpa only [Function.comp_def, f] using (u.memLp_f one_pos).comp_measurePreserving hp

private theorem coupled_tests {q : Ω → (v.W × v.I) × Space n}
    (hu : MeasurePreserving p μ u.law) (hv : MeasurePreserving q μ v.law)
    (P Q : Space n →L[ℝ] Space n) (hp : ∀ x y, ⟪P x, y⟫ + ⟪Q y, x⟫ = ⟪x, y⟫)
    (hi : ScoreTest.info μ (fun w => u.obs 1 (p w).1 (p w).2)
      (fun w => v.obs 1 (q w).1 (q w).2) ≠ ∞) :
    (∫ w, ⟪u.f 1 (p w).1 (p w).2, v.f 1 (q w).1 (q w).2⟫ ∂μ) ≤
      Real.sqrt (2 * (ScoreTest.info μ (fun w => u.obs 1 (p w).1 (p w).2)
        (fun w => v.obs 1 (q w).1 (q w).2)).toReal) *
      (Real.sqrt (∫ w, ‖P (u.f 1 w.1 w.2)‖ ^ 2 ∂u.law) +
        Real.sqrt (∫ w, ‖Q (v.f 1 w.1 w.2)‖ ^ 2 ∂v.law)) := by
  have hS : Measurable (fun w => u.obs 1 (p w).1 (p w).2) := (u.measurable_obs 1).comp hu.measurable
  have hT : Measurable (fun w => v.obs 1 (q w).1 (q w).2) := (v.measurable_obs 1).comp hv.measurable
  have hG : Measurable (fun w => (p w).2) := measurable_snd.comp hu.measurable
  have hH : Measurable (fun w => (q w).2) := measurable_snd.comp hv.measurable
  have htest := ScoreTest.complementary_tests hS hT hG (u.noise_law hu) hH (v.noise_law hv)
    (u.measurable_score 1) (v.measurable_score 1) (u.lifted_mem hu) (v.lifted_mem hv)
    (u.lifted_score hu) (v.lifted_score hv) P Q hp hi
  rw [u.projected_energy hu P, v.projected_energy hv Q] at htest
  exact htest

end Marginal

variable {ρ Δ R : ℝ}

/-- The two projected tests on the actual coupled scores. The sum of
projected energies is measured on the individual sender laws. -/
theorem receiver_tests (h : ρ ^ 2 ≤ 1)
    (P Q : Space n →L[ℝ] Space n) (hp : ∀ x y, ⟪P x, y⟫ + ⟪Q y, x⟫ = ⟪x, y⟫)
    (hi : u.unitInfo v ρ ≠ ∞) :
    (∫ w, ⟪u.f 1 w.1.1 w.2.1, v.f 1 w.1.2 (SharedNoise.correlated ρ w.2)⟫
      ∂SharedNoise.law u v) ≤
    Real.sqrt (2 * (u.unitInfo v ρ).toReal) *
      (Real.sqrt (∫ w, ‖P (u.f 1 w.1 w.2)‖ ^ 2 ∂u.law) +
        Real.sqrt (∫ w, ‖Q (v.f 1 w.1 w.2)‖ ^ 2 ∂v.law)) := by
  unfold unitInfo SharedNoise.first SharedNoise.second at *
  exact u.coupled_tests v (u.first_sample v) (u.second_sample v h) P Q hp hi

/-- The score upper bound in ordinary vector units. Divide the integral
by n for the per-coordinate convention. The signals in u and v can already
include either signed cross gain. -/
theorem score_upper (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (E₁ E₂ : Space n →L[ℝ] Space n)
    (hE : ∀ x y, ⟪E₁ x, y⟫ + ⟪E₂ y, x⟫ = ⟪x, y⟫)
    (hI : u.unitInfo v ρ ≤ ENNReal.ofReal (n * Δ / 2)) (hΔ : 0 ≤ Δ)
    (hR : (∫ p, ‖E₁ (u.f 1 p.1 p.2)‖ ^ 2 ∂u.law) +
      (∫ p, ‖E₂ (v.f 1 p.1 p.2)‖ ^ 2 ∂v.law) ≤ n * R) :
    (∫ p, ⟪u.f 1 p.1.1 p.2.1, v.f 1 p.1.2
        (ρ • p.2.1 + Real.sqrt (1 - ρ ^ 2) • p.2.2)⟫
      ∂(u.joint.dist.prod v.joint.dist).prod ((stdGaussian (Space n)).prod (stdGaussian (Space n)))) ≤
      n * Real.sqrt (2 * Δ * R) := by
  have hr : ρ ^ 2 ≤ 1 := by nlinarith
  have hi := ne_of_lt (hI.trans_lt ENNReal.ofReal_lt_top)
  exact (u.receiver_tests v hr E₁ E₂ hE hi).trans
    (ScoreTest.normalize_tests (Nat.cast_nonneg n) hΔ
      (integral_nonneg fun _ => sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _) hI hR)

end Letters.Sender

