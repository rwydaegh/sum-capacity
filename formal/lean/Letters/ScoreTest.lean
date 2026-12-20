import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.InformationTheory.KullbackLeibler.ChainRule
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-!
# An information bound for Gaussian conditional means

The test statistic is ⟪h, f⟫ - ‖h‖²/2. We apply Jensen to the conditional
law of the Gaussian, then use independence of the conditioning variable
to evaluate the exponential moment. All KL divergences are in nats.
-/

noncomputable section
namespace Letters.ScoreTest

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal RealInnerProductSpace

private theorem tangent (x : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    t * x ≤ klFun t + Real.exp x - 1 := by
  rcases ht.eq_or_lt with h | h
  · rw [← h, klFun_zero, zero_mul]
    linarith [Real.exp_pos x]
  have hb := mul_le_mul_of_nonneg_right
    (Real.log_le_sub_one_of_pos (div_pos (Real.exp_pos x) h)) h.le
  rw [Real.log_div (Real.exp_pos _).ne' h.ne', Real.log_exp, sub_mul, sub_mul,
    div_mul_cancel₀ _ h.ne'] at hb
  rw [klFun_apply]
  linarith

/-- The entropy inequality for a test with exponential moment at most one.
The extended-real bound also covers singular laws and infinite information. -/
theorem entropy_test {A : Type*} [MeasurableSpace A] {P Q : Measure A}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {X : A → ℝ} (hm : Measurable X)
    (hi : Integrable X P) (he : ∫⁻ a, ENNReal.ofReal (Real.exp (X a)) ∂Q ≤ 1) :
    ENNReal.ofReal (∫ a, X a ∂P) ≤ klDiv P Q := by
  by_cases hk : klDiv P Q = ∞
  · rw [hk]; exact le_top
  obtain ⟨hac, hl⟩ := klDiv_ne_top_iff.mp hk
  have hd := (integrable_klFun_rnDeriv_iff hac).mpr hl
  have he' : Integrable (fun a => Real.exp (X a)) Q :=
    (lintegral_ofReal_ne_top_iff_integrable hm.exp.aestronglyMeasurable
      (ae_of_all _ fun _ => (Real.exp_pos _).le)).mp (ne_top_of_le_ne_top ENNReal.one_ne_top he)
  rw [← ofReal_integral_eq_lintegral_ofReal he' (ae_of_all _ fun _ => (Real.exp_pos _).le),
    ENNReal.ofReal_le_iff_le_toReal ENNReal.one_ne_top, ENNReal.toReal_one] at he
  have hb := integral_mono ((integrable_toReal_rnDeriv_mul_iff hac).mpr hi)
    ((hd.add he').sub (integrable_const (1 : ℝ))) (fun a => tangent (X a) ENNReal.toReal_nonneg)
  rw [integral_toReal_rnDeriv_mul hac, integral_sub' (hd.add he') (integrable_const _),
    integral_add' hd he', integral_const, probReal_univ, one_smul] at hb
  rw [ENNReal.ofReal_le_iff_le_toReal hk, toReal_klDiv_eq_integral_klFun hac]
  linarith

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Exponential of the score test as a nonnegative measurable function. -/
def weight (h g : E) := ENNReal.ofReal (Real.exp (⟪h, g⟫ - ‖h‖ ^ 2 / 2))

/-- The normalized Gaussian exponential has mean one in every direction. -/
theorem gaussian_weight (h : E) : ∫⁻ g, weight h g ∂stdGaussian E = 1 := by
  have law : HasLaw (innerSL ℝ h) (gaussianReal 0 (‖h‖ ^ 2).toNNReal) (stdGaussian E) := by
    refine ⟨by fun_prop, ?_⟩
    rw [IsGaussian.map_eq_gaussianReal, integral_strongDual_stdGaussian,
      variance_dual_stdGaussian, innerSL_apply_norm]
  have hm := mgf_gaussianReal law 1
  have hi := mgf_pos_iff.mp (hm.symm ▸ Real.exp_pos _ : 0 < mgf (innerSL ℝ h) (stdGaussian E) 1)
  simp only [mgf, one_mul, innerSL_apply_apply, zero_add, one_pow, mul_one,
    Real.coe_toNNReal _ (sq_nonneg _)] at hm hi
  unfold weight
  simp_rw [Real.exp_sub]
  rw [← ofReal_integral_eq_lintegral_ofReal (hi.div_const _)
    (ae_of_all _ fun _ => by positivity), integral_div, hm, div_self (Real.exp_pos _).ne',
    ENNReal.ofReal_one]

private theorem exp_jensen {A : Type*} [MeasurableSpace A] {ν : Measure A}
    [IsProbabilityMeasure ν] {f : A → ℝ} (hi : Integrable f ν) :
    ENNReal.ofReal (Real.exp (∫ g, f g ∂ν)) ≤ ∫⁻ g, ENNReal.ofReal (Real.exp (f g)) ∂ν := by
  by_cases htop : ∫⁻ g, ENNReal.ofReal (Real.exp (f g)) ∂ν = ∞
  · rw [htop]; exact le_top
  have he : Integrable (fun g => Real.exp (f g)) ν :=
    (lintegral_ofReal_ne_top_iff_integrable
      (Real.continuous_exp.comp_aestronglyMeasurable hi.1)
      (ae_of_all _ fun _ => (Real.exp_pos _).le)).mp htop
  rw [← ofReal_integral_eq_lintegral_ofReal he (ae_of_all _ fun _ => (Real.exp_pos _).le)]
  exact ENNReal.ofReal_le_ofReal (convexOn_exp.map_integral_le
    Real.continuous_exp.continuousOn isClosed_univ (ae_of_all _ fun _ => Set.mem_univ _) hi he)

omit [BorelSpace E] in
/-- Jensen on each posterior, including those with an infinite exponential moment. -/
theorem jensen_weight (h : E) {ν : Measure E} [IsProbabilityMeasure ν]
    (hi : Integrable id ν) :
    weight h (∫ g, g ∂ν) ≤ ∫⁻ g, weight h g ∂ν := by
  have hj : Integrable (fun g : E => ⟪h, g⟫) ν := hi.const_inner h
  have hb := exp_jensen (hj.sub (integrable_const (‖h‖ ^ 2 / 2)))
  rw [integral_sub' hj (integrable_const _), integral_const, probReal_univ, one_smul,
    integral_inner (show Integrable (fun x : E => x) ν from hi)] at hb
  exact hb

variable {Ω A B D : Type*} [MeasurableSpace Ω] [mA : MeasurableSpace A]
    [MeasurableSpace B] [MeasurableSpace D] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {S : Ω → A} {T : Ω → B} {c : A → D} {G : Ω → E}

/-- A measurable version of the Gaussian conditional mean as a function of the observation. -/
def mean (μ : Measure Ω) [IsProbabilityMeasure μ] (S : Ω → A) (G : Ω → E) (s : A) :=
  ∫ g, g ∂condDistrib G S μ s

theorem measurable_mean : Measurable (mean μ S G) :=
  (measurable_snd.stronglyMeasurable.integral_condDistrib
    (X := S) (Y := G) (μ := μ)).measurable

private theorem posterior_integrable (hS : Measurable S) (hG : Measurable G)
    (hl : μ.map G = stdGaussian E) :
    ∀ᵐ s ∂μ.map S, Integrable id (condDistrib G S μ s) := by
  have hi : Integrable id (μ.map G) := hl.symm ▸ IsGaussian.integrable_id
  have hi' : Integrable (fun p : A × E => p.2) (μ.map fun ω => (S ω, G ω)) := by
    rw [integrable_map_measure (by fun_prop) (hS.prodMk hG).aemeasurable]
    exact hi.comp_measurable hG
  exact hi'.condDistrib_ae_map hS.aemeasurable hG.aemeasurable

/-- Integrating the posterior jointly with the conditioning variable recovers
the product law whenever the latter is independent of the Gaussian. -/
private theorem posterior_fubini (hS : Measurable S) (hc : Measurable c)
    (hG : Measurable G) (hl : μ.map G = stdGaussian E)
    (hind : IndepFun (c ∘ S) G μ) {q : D × E → ℝ≥0∞} (hq : Measurable q) :
    (∫⁻ s, ∫⁻ g, q (c s, g) ∂condDistrib G S μ s ∂μ.map S) =
      ∫⁻ d, ∫⁻ g, q (d, g) ∂stdGaussian E ∂μ.map (c ∘ S) := by
  have hm : Measurable (fun p : A × E => q (c p.1, p.2)) := by fun_prop
  rw [← Measure.lintegral_compProd hm, compProd_map_condDistrib hS.aemeasurable hG.aemeasurable,
    lintegral_map hm (hS.prodMk hG)]
  have he := hind.map_prod_eq_prod_map_map (hc.comp hS).aemeasurable hG.aemeasurable
  rw [hl] at he
  rw [← lintegral_prod q hq.aemeasurable, ← he, lintegral_map hq ((hc.comp hS).prodMk hG)]
  rfl

/-- Conditional Jensen under a reference law where the test sees only the
conditioning variable and a fresh draw from an arbitrary Markov kernel. -/
theorem reference_weight (hS : Measurable S) (hc : Measurable c)
    (hG : Measurable G) (hl : μ.map G = stdGaussian E)
    (hind : IndepFun (c ∘ S) G μ) (K : Kernel D B) [IsMarkovKernel K]
    {h : D × B → E} (hh : Measurable h) :
    ∫⁻ p, weight (h (c p.1, p.2)) (mean μ S G p.1) ∂(μ.map S ⊗ₘ K.comap c hc) ≤ 1 := by
  let q := fun p : D × E => ∫⁻ t, weight (h (p.1, t)) p.2 ∂K p.1
  have hq : Measurable q := by
    have hm : Measurable (fun p : (D × E) × B => weight (h (p.1.1, p.2)) p.1.2) := by
      unfold weight
      fun_prop
    exact hm.lintegral_kernel_prod_right' (κ := K.comap Prod.fst measurable_fst)
  have he (d : D) : (∫⁻ g, q (d, g) ∂stdGaussian E) = 1 := by
    dsimp only [q]
    rw [lintegral_lintegral_swap (by unfold Function.uncurry weight; fun_prop)]
    simp [gaussian_weight]
  have hf := posterior_fubini hS hc hG hl hind hq
  simp_rw [he] at hf
  have : IsProbabilityMeasure (μ.map (c ∘ S)) := (Measure.isProbabilityMeasure_map_iff
    (hc.comp hS).aemeasurable).mpr inferInstance
  simp at hf
  have hm : Measurable (fun p : A × B => weight (h (c p.1, p.2)) (mean μ S G p.1)) := by
    have hmean : Measurable (mean μ S G) := measurable_mean
    unfold weight
    fun_prop
  rw [Measure.lintegral_compProd hm]
  refine le_trans ?_ hf.le
  apply lintegral_mono_ae
  filter_upwards [posterior_integrable hS hG hl] with s hs
  dsimp only [q]
  rw [lintegral_lintegral_swap (by unfold Function.uncurry weight; fun_prop)]
  exact lintegral_mono fun t => jensen_weight (h (c s, t)) hs

omit [IsProbabilityMeasure μ] in
private theorem gaussian_memLp (hG : Measurable G) (hl : μ.map G = stdGaussian E) :
    MemLp G 2 μ := by
  have hi : MemLp id 2 (μ.map G) := by rw [hl]; exact IsGaussian.memLp_two_id
  exact hi.comp_of_map hG.aemeasurable

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [IsProbabilityMeasure μ] in
private theorem integrable_pair {u v : Ω → E} (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) :
    Integrable (fun ω => ⟪u ω, v ω⟫) μ :=
  (hu.norm.integrable_mul hv.norm).mono'
    (hu.aestronglyMeasurable.inner hv.aestronglyMeasurable)
    (ae_of_all _ fun _ => norm_inner_le_norm _ _)

/-- Test against any Markov reference law for the second observation.
Here the first observation `S` includes the shared information `c ∘ S`. -/
theorem score_test_kernel (hS : Measurable S) (hT : Measurable T) (hc : Measurable c)
    (hG : Measurable G) (hl : μ.map G = stdGaussian E)
    (hind : IndepFun (c ∘ S) G μ) (K : Kernel D B) [IsMarkovKernel K]
    {h : D × B → E} (hh : Measurable h)
    (h₂ : MemLp (fun ω => h (c (S ω), T ω)) 2 μ) :
    ENNReal.ofReal ((∫ ω, ⟪h (c (S ω), T ω), (μ[G | mA.comap S]) ω⟫ ∂μ) -
      (∫ ω, ‖h (c (S ω), T ω)‖ ^ 2 ∂μ) / 2) ≤
      klDiv (μ.map fun ω => (S ω, T ω)) (μ.map S ⊗ₘ K.comap c hc) := by
  let X := fun p : A × B =>
    ⟪h (c p.1, p.2), mean μ S G p.1⟫ - ‖h (c p.1, p.2)‖ ^ 2 / 2
  have hm : Measurable X := by
    have hmean : Measurable (mean μ S G) := measurable_mean
    unfold X
    fun_prop
  have hg := gaussian_memLp hG hl
  have hce : μ[G | mA.comap S] =ᵐ[μ] fun ω => mean μ S G (S ω) :=
    condExp_ae_eq_integral_condDistrib' hS (hg.integrable (by norm_num))
  have hmean : MemLp (fun ω => mean μ S G (S ω)) 2 μ :=
    (hg.condExp (m := mA.comap S) (by norm_num)).ae_eq hce
  have hdot := integrable_pair h₂ hmean
  have hnorm := h₂.norm.integrable_sq
  have hi : Integrable X (μ.map fun ω => (S ω, T ω)) := by
    rw [integrable_map_measure hm.aestronglyMeasurable (hS.prodMk hT).aemeasurable]
    exact hdot.sub (hnorm.div_const _)
  have he : (∫ p, X p ∂(μ.map fun ω => (S ω, T ω))) =
      (∫ ω, ⟪h (c (S ω), T ω), (μ[G | mA.comap S]) ω⟫ ∂μ) -
      (∫ ω, ‖h (c (S ω), T ω)‖ ^ 2 ∂μ) / 2 := by
    rw [integral_map (hS.prodMk hT).aemeasurable hm.aestronglyMeasurable]
    dsimp only [X]
    rw [integral_sub hdot (hnorm.div_const _), integral_div]
    congr 1
    apply integral_congr_ae
    filter_upwards [hce] with ω hω
    rw [hω]
  have : IsProbabilityMeasure (μ.map S) :=
    (Measure.isProbabilityMeasure_map_iff hS.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (μ.map fun ω => (S ω, T ω)) :=
    (Measure.isProbabilityMeasure_map_iff (hS.prodMk hT).aemeasurable).mpr inferInstance
  rw [← he]
  exact entropy_test hm hi (reference_weight hS hc hG hl hind K hh)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [IsProbabilityMeasure μ] in
/-- The optimized test. The discriminant argument includes the zero-test case. -/
theorem optimize {F H : Ω → E} {I : ℝ≥0∞} (hi : I ≠ ∞)
    (ht : ∀ a : ℝ, ENNReal.ofReal ((∫ ω, ⟪a • H ω, F ω⟫ ∂μ) -
      (∫ ω, ‖a • H ω‖ ^ 2 ∂μ) / 2) ≤ I) :
    |∫ ω, ⟪H ω, F ω⟫ ∂μ| ≤ Real.sqrt (2 * I.toReal) * Real.sqrt (∫ ω, ‖H ω‖ ^ 2 ∂μ) := by
  let x := ∫ ω, ⟪H ω, F ω⟫ ∂μ
  let y := ∫ ω, ‖H ω‖ ^ 2 ∂μ
  have hb (a : ℝ) : 0 ≤ y * (a * a) + (-2 * x) * a + 2 * I.toReal := by
    have hh := (ENNReal.ofReal_le_iff_le_toReal hi).mp (ht a)
    simp_rw [real_inner_smul_left, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      integral_const_mul] at hh
    unfold x y
    linarith
  have hd := discrim_le_zero hb
  rw [discrim] at hd
  rw [← Real.sqrt_mul (by positivity)]
  exact Real.abs_le_sqrt (show x ^ 2 ≤ 2 * I.toReal * y by linarith)

/-- Score test without conditioning. The KL is the mutual information
between `S` and `T`, including when the joint law is singular. -/
theorem score_test (hS : Measurable S) (hT : Measurable T)
    (hG : Measurable G) (hl : μ.map G = stdGaussian E)
    {h : B → E} (hh : Measurable h) (h₂ : MemLp (h ∘ T) 2 μ) :
    ENNReal.ofReal ((∫ ω, ⟪h (T ω), (μ[G | mA.comap S]) ω⟫ ∂μ) -
      (∫ ω, ‖h (T ω)‖ ^ 2 ∂μ) / 2) ≤
      klDiv (μ.map fun ω => (S ω, T ω)) ((μ.map S).prod (μ.map T)) := by
  have : IsProbabilityMeasure (μ.map T) :=
    (Measure.isProbabilityMeasure_map_iff hT.aemeasurable).mpr inferInstance
  rw [← Measure.compProd_const]
  exact score_test_kernel hS hT (c := fun _ => ()) measurable_const hG hl
    (indepFun_const_left () G) (Kernel.const Unit (μ.map T)) (h := h ∘ Prod.snd)
    (hh.comp measurable_snd) h₂

/-- Correlation form of the unconditional score test. -/
theorem score_correlation (hS : Measurable S) (hT : Measurable T)
    (hG : Measurable G) (hl : μ.map G = stdGaussian E)
    {h : B → E} (hh : Measurable h) (h₂ : MemLp (h ∘ T) 2 μ)
    (hi : klDiv (μ.map fun ω => (S ω, T ω)) ((μ.map S).prod (μ.map T)) ≠ ∞) :
    |∫ ω, ⟪h (T ω), (μ[G | mA.comap S]) ω⟫ ∂μ| ≤
      Real.sqrt (2 * (klDiv (μ.map fun ω => (S ω, T ω)) ((μ.map S).prod (μ.map T))).toReal) *
      Real.sqrt (∫ ω, ‖h (T ω)‖ ^ 2 ∂μ) :=
  optimize (F := μ[G | mA.comap S]) (H := h ∘ T) hi fun a =>
    score_test hS hT hG hl (h := fun t => a • h t) (by fun_prop) (h₂.const_smul a)

variable [StandardBorelSpace B] [Nonempty B] {C : Ω → D}

/-- Conditional mutual information in nats. The reference law keeps the
joint law of `(S,C)` and resamples `T` from its conditional law given `C`. -/
def conditionalInfo (μ : Measure Ω) [IsProbabilityMeasure μ] (S : Ω → A)
    (T : Ω → B) (C : Ω → D) :=
  klDiv (μ.map fun ω => ((S ω, C ω), T ω))
    ((μ.map fun ω => (S ω, C ω)) ⊗ₘ (condDistrib T C μ).comap Prod.snd measurable_snd)

/-- The score test with arbitrary side information independent of the Gaussian.
The statistic `h` may depend jointly on the side information and the second observation. -/
theorem conditional_score_test (hS : Measurable S) (hT : Measurable T) (hC : Measurable C)
    (hG : Measurable G) (hl : μ.map G = stdGaussian E) (hind : IndepFun C G μ)
    {h : D × B → E} (hh : Measurable h) (h₂ : MemLp (fun ω => h (C ω, T ω)) 2 μ) :
    ENNReal.ofReal ((∫ ω, ⟪h (C ω, T ω), (μ[G | mA.comap S ⊔
      (inferInstance : MeasurableSpace D).comap C]) ω⟫ ∂μ) -
      (∫ ω, ‖h (C ω, T ω)‖ ^ 2 ∂μ) / 2) ≤ conditionalInfo μ S T C := by
  rw [← MeasurableSpace.comap_prodMk]
  exact score_test_kernel (hS.prodMk hC) hT measurable_snd hG hl hind
    (condDistrib T C μ) hh h₂

/-- Correlation form of the conditional score test. -/
theorem conditional_score_correlation (hS : Measurable S) (hT : Measurable T)
    (hC : Measurable C) (hG : Measurable G) (hl : μ.map G = stdGaussian E)
    (hind : IndepFun C G μ) {h : D × B → E} (hh : Measurable h)
    (h₂ : MemLp (fun ω => h (C ω, T ω)) 2 μ) (hi : conditionalInfo μ S T C ≠ ∞) :
    |∫ ω, ⟪h (C ω, T ω), (μ[G | mA.comap S ⊔
      (inferInstance : MeasurableSpace D).comap C]) ω⟫ ∂μ| ≤
      Real.sqrt (2 * (conditionalInfo μ S T C).toReal) *
      Real.sqrt (∫ ω, ‖h (C ω, T ω)‖ ^ 2 ∂μ) :=
  optimize (F := μ[G | mA.comap S ⊔ (inferInstance : MeasurableSpace D).comap C])
    (H := fun ω => h (C ω, T ω)) hi fun a =>
    conditional_score_test hS hT hC hG hl hind (h := fun p => a • h p)
      (by fun_prop) (h₂.const_smul a)

section Chain

variable {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]

/-- Mutual information in nats. -/
def info (μ : Measure Ω) (U : Ω → X) (V : Ω → Y) :=
  klDiv (μ.map fun ω => (U ω, V ω)) ((μ.map U).prod (μ.map V))

private theorem kl_transport {P Q : Measure X} [IsFiniteMeasure P] [IsFiniteMeasure Q]
    {f : X → Y} {g : Y → X} (hf : Measurable f) (hg : Measurable g)
    (hi : Function.LeftInverse g f) : klDiv (P.map f) (Q.map f) = klDiv P Q := by
  refine le_antisymm (klDiv_map_le P Q hf) ?_
  have h := klDiv_map_le (P.map f) (Q.map f) hg
  rwa [Measure.map_map hg hf, Measure.map_map hg hf, hi.id, Measure.map_id, Measure.map_id] at h

theorem info_comm {U : Ω → X} {V : Ω → Y} (hU : Measurable U) (hV : Measurable V) :
    info μ U V = info μ V U := by
  unfold info
  rw [← kl_transport (P := μ.map fun ω => (U ω, V ω)) measurable_swap measurable_swap
    (fun _ => rfl), Measure.prod_swap, Measure.map_map measurable_swap (hU.prodMk hV)]
  rfl

private theorem product_reference (P : Measure X) (Q : Measure Y) [IsFiniteMeasure P]
    [IsFiniteMeasure Q] (K : Kernel Y Z) [IsMarkovKernel K] :
    ((P.prod Q) ⊗ₘ K.comap Prod.snd measurable_snd).map MeasurableEquiv.prodAssoc =
      P.prod (Q ⊗ₘ K) := by
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  have hm : Measurable (fun p : (X × Y) × Z => f (MeasurableEquiv.prodAssoc p)) := by fun_prop
  rw [lintegral_map hf (by fun_prop), Measure.lintegral_compProd hm,
    lintegral_prod _ (hm.lintegral_kernel_prod_right' (κ := K.comap Prod.snd measurable_snd)).aemeasurable,
    lintegral_prod f hf.aemeasurable]
  apply lintegral_congr_ae
  filter_upwards with x
  rw [Measure.lintegral_compProd (f := fun p : Y × Z => f (x, p)) (by fun_prop)]
  rfl

/-- Chain rule without requiring finite mutual information. -/
theorem info_chain (hS : Measurable S) (hT : Measurable T) (hC : Measurable C) :
    info μ S (fun ω => (C ω, T ω)) = info μ S C + conditionalInfo μ S T C := by
  let K : Kernel (A × D) B := (condDistrib T C μ).comap (Prod.snd : A × D → D) measurable_snd
  have he := klDiv_compProd_eq_add (μ.map fun ω => (S ω, C ω)) ((μ.map S).prod (μ.map C))
    (condDistrib T (fun ω => (S ω, C ω)) μ) K
  rw [compProd_map_condDistrib (hS.prodMk hC).aemeasurable hT.aemeasurable] at he
  unfold info conditionalInfo
  rw [← he, ← kl_transport (P := μ.map fun ω => ((S ω, C ω), T ω))
    (f := MeasurableEquiv.prodAssoc) (g := MeasurableEquiv.prodAssoc.symm)
    (by fun_prop) (by fun_prop) (fun _ => rfl)]
  unfold K
  rw [product_reference, compProd_map_condDistrib hC.aemeasurable hT.aemeasurable,
    Measure.map_map (by fun_prop) ((hS.prodMk hC).prodMk hT)]
  rfl


variable [StandardBorelSpace A] [Nonempty A]

omit [StandardBorelSpace B] [Nonempty B] in
private theorem reference_lintegral (hS : Measurable S) (hC : Measurable C)
    (K : Kernel D B) [IsMarkovKernel K] {f : (A × D) × B → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ p, f p ∂(μ.map fun ω => (S ω, C ω)) ⊗ₘ K.comap Prod.snd measurable_snd) =
      ∫⁻ d, ∫⁻ s, ∫⁻ t, f ((s, d), t) ∂K d ∂condDistrib S C μ d ∂μ.map C := by
  let q := fun p : D × A => ∫⁻ t, f ((p.2, p.1), t) ∂K p.1
  have hq : Measurable q := by
    have hm : Measurable (fun p : (D × A) × B => f ((p.1.2, p.1.1), p.2)) := by fun_prop
    exact hm.lintegral_kernel_prod_right' (κ := K.comap Prod.fst measurable_fst)
  change _ = ∫⁻ d, ∫⁻ s, q (d, s) ∂condDistrib S C μ d ∂μ.map C
  rw [Measure.lintegral_compProd hf,
    lintegral_map (hf.lintegral_kernel_prod_right' (κ := K.comap Prod.snd measurable_snd)) (hS.prodMk hC),
    ← Measure.lintegral_compProd hq, compProd_map_condDistrib hC.aemeasurable hS.aemeasurable,
    lintegral_map hq (hC.prodMk hS)]
  rfl

/-- Symmetry of conditional mutual information, by Fubini under each product law. -/
theorem conditionalInfo_comm (hS : Measurable S) (hT : Measurable T) (hC : Measurable C) :
    conditionalInfo μ S T C = conditionalInfo μ T S C := by
  let swap := fun p : (A × D) × B => ((p.2, p.1.2), p.1.1)
  have hs : Measurable swap := by unfold swap; fun_prop
  have he : (((μ.map fun ω => (S ω, C ω)) ⊗ₘ
      (condDistrib T C μ).comap Prod.snd measurable_snd).map swap) =
      (μ.map fun ω => (T ω, C ω)) ⊗ₘ (condDistrib S C μ).comap Prod.snd measurable_snd := by
    refine Measure.ext_of_lintegral _ fun f hf => ?_
    rw [lintegral_map hf hs, reference_lintegral hS hC _ (f := fun p => f (swap p)) (by fun_prop),
      reference_lintegral hT hC _ hf]
    apply lintegral_congr_ae
    filter_upwards with d
    exact lintegral_lintegral_swap (f := fun s t => f ((t, d), s))
      (by unfold Function.uncurry; fun_prop)
  unfold conditionalInfo
  rw [← kl_transport hs (g := fun p => ((p.2, p.1.2), p.1.1)) (by fun_prop) (fun _ => rfl),
    he, Measure.map_map hs ((hS.prodMk hC).prodMk hT)]
  rfl


variable {W : Type*} [MeasurableSpace W]

private theorem kl_append {P Q : Measure X} [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (R : Measure Y) [IsProbabilityMeasure R] {f : X × Y → Z} (hf : Measurable f) :
    klDiv ((P.prod R).map f) ((Q.prod R).map f) ≤ klDiv P Q := by
  refine (klDiv_map_le _ _ hf).trans_eq ?_
  simpa only [Measure.compProd_const] using klDiv_compProd_left P Q (Kernel.const X R)

/-- An observation obtained by processing `V` with independent noise carries
at most as much information about `U` as `V` does. -/
theorem info_noise {U : Ω → X} {V : Ω → Y} {N : Ω → Z}
    (hU : Measurable U) (hV : Measurable V) (hN : Measurable N)
    (hind : IndepFun (fun ω => (U ω, V ω)) N μ) {w : Y × Z → W} (hw : Measurable w) :
    info μ U (fun ω => w (V ω, N ω)) ≤ info μ U V := by
  let f := fun p : (X × Y) × Z => (p.1.1, w (p.1.2, p.2))
  have hf : Measurable f := by unfold f; fun_prop
  have : IsProbabilityMeasure (μ.map N) :=
    (Measure.isProbabilityMeasure_map_iff hN.aemeasurable).mpr inferInstance
  have hp := hind.map_prod_eq_prod_map_map (hU.prodMk hV).aemeasurable hN.aemeasurable
  have hv : IndepFun V N μ := hind.comp measurable_snd measurable_id
  have hq : (((μ.map U).prod (μ.map V)).prod (μ.map N)).map f =
      (μ.map U).prod (μ.map fun ω => w (V ω, N ω)) := by
    have h := Measure.map_prod_map (μ.map U) ((μ.map V).prod (μ.map N)) measurable_id hw
    rw [Measure.map_id, ← Measure.prodAssoc_prod, Measure.map_map (by fun_prop) (by fun_prop)] at h
    rw [← hv.map_prod_eq_prod_map_map hV.aemeasurable hN.aemeasurable,
      Measure.map_map hw (hV.prodMk hN)] at h
    exact h.symm
  have hk := kl_append (P := μ.map fun ω => (U ω, V ω)) (Q := (μ.map U).prod (μ.map V))
    (μ.map N) hf
  rw [hq, ← hp, Measure.map_map hf ((hU.prodMk hV).prodMk hN)] at hk
  exact hk

private theorem resample_noise {U : Ω → X} {N : Ω → Z}
    (hU : Measurable U) (hC : Measurable C) (hN : Measurable N)
    (hind : IndepFun (fun ω => (U ω, C ω)) N μ) (K : Kernel D Y) [IsMarkovKernel K]
    {w : X × Z → W} (hw : Measurable w) :
    ((((μ.map fun ω => (U ω, C ω)) ⊗ₘ K.comap Prod.snd measurable_snd).prod (μ.map N)).map
      (fun p => ((w (p.1.1.1, p.2), p.1.1.2), p.1.2))) =
      (μ.map fun ω => (w (U ω, N ω), C ω)) ⊗ₘ K.comap Prod.snd measurable_snd := by
  let F := fun p : ((X × D) × Y) × Z => ((w (p.1.1.1, p.2), p.1.1.2), p.1.2)
  let L := fun p : (X × D) × Z => (w (p.1.1, p.2), p.1.2)
  have hF : Measurable F := by unfold F; fun_prop
  have hL : Measurable L := by unfold L; fun_prop
  have hmap : ((μ.map fun ω => (U ω, C ω)).prod (μ.map N)).map L =
      μ.map fun ω => (w (U ω, N ω), C ω) := by
    rw [← hind.map_prod_eq_prod_map_map (hU.prodMk hC).aemeasurable hN.aemeasurable,
      Measure.map_map hL ((hU.prodMk hC).prodMk hN)]
    rfl
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  have hfm : Measurable (fun p => f (F p)) := hf.comp hF
  have hl := hf.lintegral_kernel_prod_right' (κ := K.comap Prod.snd measurable_snd)
  have hl' : Measurable (fun p => ∫⁻ t, f (L p, t) ∂(K.comap Prod.snd measurable_snd) (L p)) :=
    hl.comp hL
  rw [lintegral_map hf hF, lintegral_prod _ hfm.aemeasurable,
    Measure.lintegral_compProd (hfm.lintegral_prod_right' (ν := μ.map N)), ← hmap,
    Measure.lintegral_compProd hf, lintegral_map hl hL, lintegral_prod _ hl'.aemeasurable]
  apply lintegral_congr_ae
  filter_upwards with p
  exact lintegral_lintegral_swap (f := fun t n => f ((w (p.1, n), p.2), t))
    (by unfold Function.uncurry; fun_prop)

/-- Conditional data processing with fresh noise on the first observation. -/
theorem conditionalInfo_noise {U : Ω → X} {N : Ω → Z} (hU : Measurable U)
    (hT : Measurable T) (hC : Measurable C) (hN : Measurable N)
    (hind : IndepFun (fun ω => ((U ω, C ω), T ω)) N μ)
    {w : X × Z → W} (hw : Measurable w) :
    conditionalInfo μ (fun ω => w (U ω, N ω)) T C ≤ conditionalInfo μ U T C := by
  let F := fun p : ((X × D) × B) × Z => ((w (p.1.1.1, p.2), p.1.1.2), p.1.2)
  have hF : Measurable F := by unfold F; fun_prop
  have : IsProbabilityMeasure (μ.map N) :=
    (Measure.isProbabilityMeasure_map_iff hN.aemeasurable).mpr inferInstance
  have hk := kl_append (P := μ.map fun ω => ((U ω, C ω), T ω))
    (Q := (μ.map fun ω => (U ω, C ω)) ⊗ₘ (condDistrib T C μ).comap Prod.snd measurable_snd)
    (μ.map N) hF
  rw [← hind.map_prod_eq_prod_map_map ((hU.prodMk hC).prodMk hT).aemeasurable hN.aemeasurable,
    Measure.map_map hF (((hU.prodMk hC).prodMk hT).prodMk hN)] at hk
  have hind' : IndepFun (fun ω => (U ω, C ω)) N μ := hind.comp measurable_fst measurable_id
  unfold F at hk
  rw [resample_noise hU hC hN hind' (condDistrib T C μ) hw] at hk
  exact hk


private theorem info_snd {U : Ω → X} {V : Ω → Y} {R : Ω → Z}
    (hU : Measurable U) (hV : Measurable V) (hR : Measurable R) :
    info μ U V ≤ info μ U (fun ω => (R ω, V ω)) := by
  let f := Prod.map (id : X → X) (Prod.snd : Z × Y → Y)
  have hf : Measurable f := by unfold f; fun_prop
  have hk := klDiv_map_le (μ.map fun ω => (U ω, R ω, V ω))
    ((μ.map U).prod (μ.map fun ω => (R ω, V ω))) hf
  unfold f at hk
  rw [← Measure.map_prod_map _ _ measurable_id measurable_snd, Measure.map_id,
    Measure.map_map measurable_snd (hR.prodMk hV),
    Measure.map_map hf (hU.prodMk (hR.prodMk hV))] at hk
  exact hk

omit [StandardBorelSpace A] [Nonempty A] in
/-- Splitting off an observation `C` produced from `T` and fresh noise. -/
theorem noise_chain {N : Ω → Z} {k : B × Z → D} (hS : Measurable S) (hT : Measurable T)
    (hN : Measurable N) (hk : Measurable k) (hc : C = fun ω => k (T ω, N ω))
    (hind : IndepFun (fun ω => (S ω, T ω)) N μ) :
    info μ S T = info μ S C + conditionalInfo μ S T C := by
  subst C
  have hC : Measurable (fun ω => k (T ω, N ω)) := hk.comp (hT.prodMk hN)
  rw [← info_chain hS hT hC]
  refine le_antisymm (info_snd hS hT (hk.comp (hT.prodMk hN))) ?_
  exact info_noise hS hT hN hind (w := fun p => (k p, p.1)) (hk.prodMk measurable_fst)

omit [StandardBorelSpace A] [Nonempty A] in
/-- Two noisy observations, as in the heating argument. The right noise `N` is
independent of `(S,T)`, and the left noise `M` is independent of `(S,C,T)`. -/
theorem heated_chain [StandardBorelSpace W] [Nonempty W]
    {N : Ω → Z} {k : B × Z → D} {M : Ω → Y} {w : A × Y → W} {U : Ω → W}
    (hS : Measurable S) (hT : Measurable T) (hN : Measurable N) (hk : Measurable k)
    (hc : C = fun ω => k (T ω, N ω)) (hn : IndepFun (fun ω => (S ω, T ω)) N μ)
    (hM : Measurable M) (hw : Measurable w) (hu : U = fun ω => w (S ω, M ω))
    (hm : IndepFun (fun ω => ((S ω, C ω), T ω)) M μ) :
    info μ S C + conditionalInfo μ T U C ≤ info μ S T := by
  have hC : Measurable C := hc.symm ▸ hk.comp (hT.prodMk hN)
  have hU : Measurable U := hu.symm ▸ hw.comp (hS.prodMk hM)
  rw [noise_chain hS hT hN hk hc hn, conditionalInfo_comm hT hU hC]
  exact add_le_add le_rfl (hu.symm ▸ conditionalInfo_noise hS hT hC hM hm hw)


omit [StandardBorelSpace A] [Nonempty A] in
/-- The two tests used after heating. Here `C` and `U` denote the noisy versions
of `T` and `S`. The two Gaussian vectors need not be mutually independent.
The second test may use both `C` and `U`. -/
theorem two_score_tests [StandardBorelSpace W] [Nonempty W]
    {N : Ω → Z} {k : B × Z → D} {M : Ω → Y} {w : A × Y → W} {U : Ω → W} {G₀ : Ω → E}
    (hS : Measurable S) (hT : Measurable T) (hN : Measurable N) (hk : Measurable k)
    (hc : C = fun ω => k (T ω, N ω)) (hn : IndepFun (fun ω => (S ω, T ω)) N μ)
    (hM : Measurable M) (hw : Measurable w) (hu : U = fun ω => w (S ω, M ω))
    (hm : IndepFun (fun ω => ((S ω, C ω), T ω)) M μ)
    (hG : Measurable G) (hl : μ.map G = stdGaussian E)
    (hG₀ : Measurable G₀) (hl₀ : μ.map G₀ = stdGaussian E) (hind : IndepFun C G₀ μ)
    {h : D → E} {j : D × W → E} (hh : Measurable h) (hj : Measurable j)
    (hh₂ : MemLp (h ∘ C) 2 μ) (hj₂ : MemLp (fun ω => j (C ω, U ω)) 2 μ) :
    ENNReal.ofReal ((∫ ω, ⟪h (C ω), (μ[G | mA.comap S]) ω⟫ ∂μ) -
      (∫ ω, ‖h (C ω)‖ ^ 2 ∂μ) / 2) +
    ENNReal.ofReal ((∫ ω, ⟪j (C ω, U ω), (μ[G₀ | (inferInstance : MeasurableSpace B).comap T ⊔
      (inferInstance : MeasurableSpace D).comap C]) ω⟫ ∂μ) -
      (∫ ω, ‖j (C ω, U ω)‖ ^ 2 ∂μ) / 2) ≤ info μ S T := by
  have hC : Measurable C := hc.symm ▸ hk.comp (hT.prodMk hN)
  have hU : Measurable U := hu.symm ▸ hw.comp (hS.prodMk hM)
  refine le_trans (add_le_add (score_test hS hC hG hl hh hh₂)
    (conditional_score_test hT hU hC hG₀ hl₀ hind hj hj₂)) ?_
  exact heated_chain hS hT hN hk hc hn hM hw hu hm

end Chain

end Letters.ScoreTest
