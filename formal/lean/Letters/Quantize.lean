import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.SimpleFuncDense
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.ConditionalProbability
import Mathlib.Probability.Independence.Basic

/-! Finite input approximation in the short-letter reduction.
Round the radius down and approximate the direction in the closed unit ball.
This gives a single sequence of Borel quantizers for all states and both users.

For finite inputs, use the same maps to index cells of conditional probability
vectors. Conditional expectation contracts the L¹ error, so the two coarsened
laws recover the expected value of any continuous cost on the two simplices. -/
noncomputable section

namespace Letters.Quantize
open MeasureTheory Filter NormedSpace ProbabilityTheory
open scoped Topology ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

private theorem direction_measurable : Measurable (normalize : E → E) := by
  exact measurable_id.norm.inv.smul measurable_id

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
private theorem direction_mem (x : E) : normalize x ∈ {y : E | ‖y‖ ≤ 1} := by
  change ‖normalize x‖ ≤ 1
  by_cases hx : x = 0
  · simp [hx]
  · exact (norm_normalize hx).le

private def direction (n : ℕ) : SimpleFunc E E :=
  SimpleFunc.approxOn NormedSpace.normalize direction_measurable {y : E | ‖y‖ ≤ 1} 0 (by simp) n

private def radius (n : ℕ) : SimpleFunc E ℝ :=
  (SimpleFunc.eapprox (fun x : E => ENNReal.ofReal ‖x‖) n).map ENNReal.toReal

/-- A deterministic finite alphabet map on the input space. -/
def quantizer (n : ℕ) : SimpleFunc E E :=
  ((radius n).pair (direction n)).map fun p => p.1 • p.2

theorem norm_le (n : ℕ) (x : E) : ‖quantizer n x‖ ≤ ‖x‖ := by
  have hd : ‖direction n x‖ ≤ 1 :=
    SimpleFunc.approxOn_mem direction_measurable
      (show (0 : E) ∈ {y : E | ‖y‖ ≤ 1} by simp) n x
  have hr : radius n x ≤ ‖x‖ := by
    have hm : Measurable (fun x : E => ENNReal.ofReal ‖x‖) := by fun_prop
    have h := le_iSup (fun k => SimpleFunc.eapprox (fun y : E => ENNReal.ofReal ‖y‖) k x) n
    rw [SimpleFunc.iSup_eapprox_apply hm] at h
    simpa only [ENNReal.toReal_ofReal (norm_nonneg x)] using!
      ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  change ‖radius n x • direction n x‖ ≤ _
  rw [norm_smul, Real.norm_of_nonneg (show 0 ≤ radius n x from ENNReal.toReal_nonneg)]
  exact (mul_le_of_le_one_right ENNReal.toReal_nonneg hd).trans hr

theorem tendsto_quantizer (x : E) : Tendsto (fun n => quantizer n x) atTop (𝓝 x) := by
  have hd : Tendsto (fun n => direction n x) atTop (𝓝 (normalize x)) :=
    SimpleFunc.tendsto_approxOn direction_measurable
      (show (0 : E) ∈ {y : E | ‖y‖ ≤ 1} by simp) (subset_closure (direction_mem x))
  have hr : Tendsto (fun n => radius n x) atTop (𝓝 ‖x‖) := by
    have hm : Measurable (fun x : E => ENNReal.ofReal ‖x‖) := by fun_prop
    have h := (ENNReal.tendsto_toReal ENNReal.ofReal_ne_top).comp
      (SimpleFunc.tendsto_eapprox hm x)
    rw [ENNReal.toReal_ofReal (norm_nonneg x)] at h
    exact h
  have h := hr.smul hd
  rw [norm_smul_normalize] at h
  exact h

variable {Ω : Type*} {m k : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} {X Y : Ω → E}

omit [MeasurableSpace Ω] in
theorem finite_range (n : ℕ) (X : Ω → E) : (Set.range (fun ω => quantizer n (X ω))).Finite :=
  (quantizer n).finite_range.subset fun _ ⟨ω, h⟩ => ⟨X ω, h⟩

theorem independent (h : IndepFun X Y μ) (n : ℕ) :
    IndepFun (fun ω => quantizer n (X ω)) (fun ω => quantizer n (Y ω)) μ :=
  h.comp (quantizer n).measurable (quantizer n).measurable

theorem quantized_memLp {p : ℝ≥0∞} (hX : MemLp X p μ) (n : ℕ) :
    MemLp (fun ω => quantizer n (X ω)) p μ :=
  hX.of_le ((quantizer n).measurable.comp_aemeasurable hX.aemeasurable).aestronglyMeasurable
    (Eventually.of_forall fun ω => norm_le n (X ω))

theorem square_integrable (hX : AEMeasurable X μ)
    (hi : Integrable (fun ω => ‖X ω‖ ^ 2) μ) (n : ℕ) :
    Integrable (fun ω => ‖quantizer n (X ω)‖ ^ 2) μ := by
  have hm := (quantizer n).measurable.comp_aemeasurable hX
  refine hi.mono' (hm.norm.pow_const 2).aestronglyMeasurable ?_
  filter_upwards with ω
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_le n _) _

theorem power_le (hX : AEMeasurable X μ)
    (hi : Integrable (fun ω => ‖X ω‖ ^ 2) μ) (n : ℕ) :
    (∫ ω, ‖quantizer n (X ω)‖ ^ 2 ∂μ) ≤ ∫ ω, ‖X ω‖ ^ 2 ∂μ :=
  integral_mono (square_integrable hX hi n) hi fun _ =>
    pow_le_pow_left₀ (norm_nonneg _) (norm_le n _) _

theorem tendsto_power (hX : AEMeasurable X μ)
    (hi : Integrable (fun ω => ‖X ω‖ ^ 2) μ) :
    Tendsto (fun n => ∫ ω, ‖quantizer n (X ω)‖ ^ 2 ∂μ)
      atTop (𝓝 (∫ ω, ‖X ω‖ ^ 2 ∂μ)) := by
  refine tendsto_integral_of_dominated_convergence _ (fun n =>
    (square_integrable hX hi n).aestronglyMeasurable) hi ?_ ?_
  · intro n
    filter_upwards with ω
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_le n _) _
  · filter_upwards with ω using (tendsto_quantizer (X ω)).norm.pow 2

omit [NormedSpace ℝ E] in
private theorem mean_square_of_bound {U : ℕ → Ω → E} {B : Ω → ℝ}
    (hX : AEMeasurable X μ) (hU : ∀ n, AEMeasurable (U n) μ)
    (hi : Integrable B μ) (hb : ∀ n ω, ‖U n ω - X ω‖ ^ 2 ≤ B ω)
    (ht : ∀ ω, Tendsto (fun n => U n ω) atTop (𝓝 (X ω))) :
    Tendsto (fun n => ∫ ω, ‖U n ω - X ω‖ ^ 2 ∂μ) atTop (𝓝 0) := by
  have he : (∫ _ : Ω, (0 : ℝ) ∂μ) = 0 := by simp
  rw [← he]
  refine tendsto_integral_of_dominated_convergence B (fun n =>
    (((hU n).sub hX).norm.pow_const 2).aestronglyMeasurable) hi ?_ ?_
  · intro n
    filter_upwards with ω
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hb n ω
  · filter_upwards with ω
    simpa using ((ht ω).sub (tendsto_const_nhds (x := X ω))).norm.pow 2

private theorem error_le (n : ℕ) (x : E) : ‖quantizer n x - x‖ ^ 2 ≤ 4 * ‖x‖ ^ 2 := by
  calc
    _ ≤ (‖x‖ + ‖x‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _)
      ((norm_sub_le _ _).trans (add_le_add_left (norm_le n x) _)) _
    _ = _ := by ring

/-- Mean-square convergence for every input with finite second moment. -/
theorem mean_square (hX : AEMeasurable X μ)
    (hi : Integrable (fun ω => ‖X ω‖ ^ 2) μ) :
    Tendsto (fun n => ∫ ω, ‖quantizer n (X ω) - X ω‖ ^ 2 ∂μ) atTop (𝓝 0) :=
  mean_square_of_bound hX (fun n => (quantizer n).measurable.comp_aemeasurable hX)
    (hi.const_mul 4) (fun n ω => error_le n (X ω)) (fun ω => tendsto_quantizer (X ω))

/-- If each user has a label, keeping it unchanged still preserves independence
of the two user pairs. -/
theorem independent_with_labels {I J : Type*} [MeasurableSpace I] [MeasurableSpace J]
    {W : Ω → I} {V : Ω → J}
    (h : IndepFun (fun ω => (X ω, W ω)) (fun ω => (Y ω, V ω)) μ) (n : ℕ) :
    IndepFun (fun ω => (quantizer n (X ω), W ω))
      (fun ω => (quantizer n (Y ω), V ω)) μ :=
  h.comp (((quantizer n).measurable.comp measurable_fst).prodMk measurable_snd)
    (((quantizer n).measurable.comp measurable_fst).prodMk measurable_snd)

private theorem combination_error (a b : ℝ) (n : ℕ) (x y : E) :
    ‖(a • quantizer n x + b • quantizer n y) - (a • x + b • y)‖ ^ 2 ≤
      2 * (‖a‖ ^ 2 * (4 * ‖x‖ ^ 2) + ‖b‖ ^ 2 * (4 * ‖y‖ ^ 2)) := by
  rw [add_sub_add_comm, ← smul_sub, ← smul_sub]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans ?_
  refine add_sq_le.trans ?_
  rw [norm_smul, norm_smul, mul_pow, mul_pow]
  exact mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left (error_le n x) (sq_nonneg _))
    (mul_le_mul_of_nonneg_left (error_le n y) (sq_nonneg _))) (by norm_num)

/-- A common sequence of finite alphabets works for all pairs of real gains.
The two inputs may be dependent. -/
theorem mean_square_combination (hX : AEMeasurable X μ) (hY : AEMeasurable Y μ)
    (hi : Integrable (fun ω => ‖X ω‖ ^ 2) μ) (hj : Integrable (fun ω => ‖Y ω‖ ^ 2) μ)
    (a b : ℝ) :
    Tendsto (fun n => ∫ ω, ‖(a • quantizer n (X ω) + b • quantizer n (Y ω)) -
      (a • X ω + b • Y ω)‖ ^ 2 ∂μ) atTop (𝓝 0) := by
  refine mean_square_of_bound ((hX.const_smul a).add (hY.const_smul b)) (fun n =>
    (((quantizer n).measurable.comp_aemeasurable hX).const_smul a).add
      (((quantizer n).measurable.comp_aemeasurable hY).const_smul b))
    ((((hi.const_mul 4).const_mul (‖a‖ ^ 2)).add
      ((hj.const_mul 4).const_mul (‖b‖ ^ 2))).const_mul 2)
    (fun n ω => combination_error a b n (X ω) (Y ω)) ?_
  intro ω
  exact ((tendsto_quantizer (X ω)).const_smul a).add ((tendsto_quantizer (Y ω)).const_smul b)

section Centering

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [IsProbabilityMeasure μ] {Z : Ω → H}

/-- Removing the mean in one state saves exactly the squared norm of that mean. -/
theorem centered_power (hZ : MemLp Z 2 μ) :
    (∫ ω, ‖Z ω - ∫ t, Z t ∂μ‖ ^ 2 ∂μ) =
      (∫ ω, ‖Z ω‖ ^ 2 ∂μ) - ‖∫ ω, Z ω ∂μ‖ ^ 2 := by
  let m := ∫ ω, Z ω ∂μ
  have hi := hZ.integrable (by norm_num)
  have hs := (memLp_two_iff_integrable_sq_norm hZ.aestronglyMeasurable).mp hZ
  have hc := (hi.const_inner (𝕜 := ℝ) m).const_mul 2
  change (∫ ω, ‖Z ω - m‖ ^ 2 ∂μ) = (∫ ω, ‖Z ω‖ ^ 2 ∂μ) - ‖m‖ ^ 2
  simp_rw [norm_sub_sq_real, real_inner_comm m]
  rw [integral_add (hs.sub' hc) (integrable_const _), integral_sub hs hc,
    integral_const_mul, integral_inner hi, integral_const, probReal_univ, one_smul]
  change (∫ ω, ‖Z ω‖ ^ 2 ∂μ) - 2 * inner ℝ m m + ‖m‖ ^ 2 = _
  rw [real_inner_self_eq_norm_sq]
  ring

theorem centered_power_le (hZ : MemLp Z 2 μ) :
    (∫ ω, ‖Z ω - ∫ t, Z t ∂μ‖ ^ 2 ∂μ) ≤ ∫ ω, ‖Z ω‖ ^ 2 ∂μ := by
  rw [centered_power hZ]
  exact sub_le_self _ (sq_nonneg _)

variable [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]

/-- The state-dependent output translation keeps the alphabet finite. -/
def centeredQuantizer (μ : Measure Ω) (Z : Ω → H) (n : ℕ) : SimpleFunc H H :=
  (quantizer n).map fun z => z - ∫ ω, quantizer n (Z ω) ∂μ

theorem centeredQuantizer_power_le (hZ : MemLp Z 2 μ) (n : ℕ) :
    (∫ ω, ‖centeredQuantizer μ Z n (Z ω)‖ ^ 2 ∂μ) ≤ ∫ ω, ‖Z ω‖ ^ 2 ∂μ :=
  (centered_power_le (quantized_memLp hZ n)).trans (power_le hZ.aemeasurable
    ((memLp_two_iff_integrable_sq_norm hZ.aestronglyMeasurable).mp hZ) n)

theorem centeredQuantizer_mean (hZ : MemLp Z 2 μ) (n : ℕ) :
    (∫ ω, centeredQuantizer μ Z n (Z ω) ∂μ) = 0 := by
  let U := fun ω => quantizer n (Z ω)
  change (∫ ω, U ω - ∫ t, U t ∂μ ∂μ) = 0
  have hu : Integrable U μ := (quantized_memLp hZ n).integrable (by norm_num)
  rw [integral_sub hu (integrable_const _), integral_const, probReal_univ, one_smul, sub_self]

/-- Centering each finite approximation gives mean-square convergence to
the centered input. -/
theorem centered_mean_square (hZ : MemLp Z 2 μ) :
    Tendsto (fun n => ∫ ω, ‖centeredQuantizer μ Z n (Z ω) -
      (Z ω - ∫ t, Z t ∂μ)‖ ^ 2 ∂μ) atTop (𝓝 0) := by
  refine squeeze_zero (fun n => integral_nonneg fun _ => sq_nonneg _) ?_
    (mean_square hZ.aemeasurable
      ((memLp_two_iff_integrable_sq_norm hZ.aestronglyMeasurable).mp hZ))
  intro n
  let U := fun ω => quantizer n (Z ω)
  have hu : MemLp U 2 μ := quantized_memLp hZ n
  have h := centered_power_le (hu.sub hZ)
  simp only [Pi.sub_apply] at h
  rw [integral_sub (hu.integrable (by norm_num)) (hZ.integrable (by norm_num))] at h
  change (∫ ω, ‖(U ω - ∫ t, U t ∂μ) - (Z ω - ∫ t, Z t ∂μ)‖ ^ 2 ∂μ) ≤ _
  simp_rw [sub_sub_sub_comm (U _) (∫ t, U t ∂μ)]
  exact h

end Centering

section Labels

open scoped MeasureTheory

/-- The raw quantization error tends to zero in L¹. -/
theorem tendsto_L1 (hX : Integrable X μ) :
    Tendsto (fun n => eLpNorm ((fun ω => quantizer n (X ω)) - X) 1 μ) atTop (𝓝 0) := by
  have hm : ∀ n, AEStronglyMeasurable (fun ω => quantizer n (X ω)) μ :=
    fun n => ((quantizer n).measurable.comp_aemeasurable hX.aemeasurable).aestronglyMeasurable
  have h := tendsto_lintegral_norm_of_dominated_convergence (f := X) hm hX.norm.2
    (fun n => Eventually.of_forall fun ω => norm_le n (X ω))
    (Eventually.of_forall fun ω => tendsto_quantizer (X ω))
  refine h.congr' (Eventually.of_forall fun n => ?_)
  dsimp only
  rw [eLpNorm_one_eq_lintegral_eNorm ((hm n).sub hX.aestronglyMeasurable)]
  simp

variable [CompleteSpace E]

/-- For a finite input alphabet take X to be the vector of singleton indicators,
and m the information in the old label. The index depends only on that label.
Its values name cells, and need not themselves be probability vectors. -/
def cell (μ : Measure Ω) (m : MeasurableSpace Ω) (X : Ω → E) (n : ℕ) :
    @SimpleFunc Ω m E :=
  (quantizer n).comp (μ[X | m]) stronglyMeasurable_condExp.measurable

abbrev coarse (μ : Measure Ω) (m : MeasurableSpace Ω) (X : Ω → E) (n : ℕ) :
    MeasurableSpace Ω :=
  MeasurableSpace.comap (cell (mΩ := mΩ) μ m X n) inferInstance

omit [CompleteSpace E] in
theorem coarse_le (n : ℕ) : coarse μ m X n ≤ m :=
  fun _ ⟨s, _, hs⟩ => hs ▸ @SimpleFunc.measurableSet_preimage Ω E m (cell μ m X n) s

variable [IsFiniteMeasure μ]

/-- The new conditional law is the conditional mean of the old one. -/
theorem cell_average (hm : m ≤ mΩ) (n : ℕ) :
    μ[μ[X | m] | coarse μ m X n] =ᵐ[μ] μ[X | coarse μ m X n] :=
  condExp_condExp_of_le (coarse_le n) hm

omit [IsFiniteMeasure μ] in
/-- Conditioning on the cell gives a finite-valued vector on the original space. -/
theorem coarse_simple (hm : m ≤ mΩ) (n : ℕ) :
    ∃ U : SimpleFunc Ω E, ⇑U = μ[X | coarse μ m X n] := by
  have hs : StronglyMeasurable[coarse μ m X n] (μ[X | coarse μ m X n]) :=
    stronglyMeasurable_condExp
  obtain ⟨g, -, hg⟩ := hs.exists_eq_measurable_comp
  exact ⟨((quantizer n).comp (μ[X | m])
    (stronglyMeasurable_condExp.mono hm).measurable).map g, hg.symm⟩

private theorem coarse_error_le (hm : m ≤ mΩ) (n : ℕ) :
    eLpNorm (μ[X | coarse μ m X n] - μ[X | m]) 1 μ ≤
      eLpNorm ((cell μ m X n : Ω → E) - μ[X | m]) 1 μ +
      eLpNorm ((cell μ m X n : Ω → E) - μ[X | m]) 1 μ := by
  let c := coarse μ m X n
  let : MeasurableSpace Ω := mΩ
  let P := μ[X | m]
  let Q : Ω → E := cell μ m X n
  have hcm : c ≤ mΩ := (coarse_le n).trans hm
  have hQm : Measurable[c] Q := Measurable.of_comap_le le_rfl
  have hP : Integrable P μ := integrable_condExp
  have hQ : Integrable Q μ :=
    memLp_one_iff_integrable.mp (quantized_memLp (memLp_one_iff_integrable.mpr hP) n)
  have he : μ[Q - P | c] =ᵐ[μ] Q - μ[X | c] := by
    refine (condExp_sub hQ hP c).trans ?_
    rw [condExp_of_stronglyMeasurable hcm hQm.stronglyMeasurable hQ]
    exact EventuallyEq.rfl.sub (cell_average hm n)
  have hb : eLpNorm (Q - μ[X | c]) 1 μ ≤ eLpNorm (Q - P) 1 μ :=
    (eLpNorm_congr_ae he.symm).trans_le (eLpNorm_condExp_le_eLpNorm _ le_rfl)
  change eLpNorm (μ[X | c] - P) 1 μ ≤ _
  rw [← sub_sub_sub_cancel_left P (μ[X | c]) Q]
  exact (eLpNorm_sub_le le_rfl).trans (add_le_add le_rfl hb)

/-- Coarsening the label recovers the original conditional law in L¹. -/
theorem coarse_L1 (hm : m ≤ mΩ) :
    Tendsto (fun n => eLpNorm (μ[X | coarse μ m X n] - μ[X | m]) 1 μ) atTop (𝓝 0) := by
  have h := tendsto_L1 (show Integrable (μ[X | m]) μ from integrable_condExp)
  have hh := h.add h
  rw [zero_add] at hh
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh
    (fun _ => bot_le) (coarse_error_le hm)

theorem coarse_inMeasure (hm : m ≤ mΩ) :
    TendstoInMeasure μ (fun n => μ[X | coarse μ m X n]) atTop (μ[X | m]) :=
  tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero (coarse_L1 hm)

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F] [CompleteSpace F]
    {T : Ω → F}

/-- Two users can coarsen their labels separately. Every continuous function
of their conditional laws on compact convex sets (in particular, finite
probability simplices) has convergent expectation. No independence is needed
for this limit. -/
theorem tendsto_coarse_pair (hm : m ≤ mΩ) (hk : k ≤ mΩ)
    (hX : Integrable X μ) (hT : Integrable T μ)
    {K : Set E} {L : Set F} (hK : IsCompact K) (hL : IsCompact L)
    (hcK : Convex ℝ K) (hcL : Convex ℝ L)
    (hKX : ∀ᵐ ω ∂μ, X ω ∈ K) (hLT : ∀ᵐ ω ∂μ, T ω ∈ L)
    {f : E × F → ℝ} (hf : ContinuousOn f (K ×ˢ L)) :
    Tendsto (fun n => ∫ ω, f (μ[X | coarse μ m X n] ω, μ[T | coarse μ k T n] ω) ∂μ)
      atTop (𝓝 (∫ ω, f (μ[X | m] ω, μ[T | k] ω) ∂μ)) := by
  obtain ⟨C, hC⟩ := (hK.prod hL).exists_bound_of_continuousOn hf
  have hmem : ∀ᵐ ω ∂μ, ∀ n, (μ[X | coarse μ m X n] ω, μ[T | coarse μ k T n] ω) ∈ K ×ˢ L := by
    refine ae_all_iff.mpr fun n => ?_
    filter_upwards [hcK.condExp_mem ((coarse_le (μ := μ) (X := X) n).trans hm) hX hK.isClosed hKX,
      hcL.condExp_mem ((coarse_le (μ := μ) (X := T) n).trans hk) hT hL.isClosed hLT] with ω hx ht
    exact ⟨hx, ht⟩
  have hmeas (n : ℕ) :
      AEStronglyMeasurable (fun ω => f (μ[X | coarse μ m X n] ω,
        μ[T | coarse μ k T n] ω)) μ := by
    obtain ⟨U, hU⟩ := coarse_simple (μ := μ) (X := X) hm n
    obtain ⟨V, hV⟩ := coarse_simple (μ := μ) (X := T) hk n
    rw [← hU, ← hV]
    exact ((U.pair V).map f).measurable.aestronglyMeasurable
  refine tendsto_of_subseq_tendsto fun s hs => ?_
  obtain ⟨r, hr, h₁⟩ :=
    ((coarse_inMeasure (μ := μ) (X := X) hm).comp hs).exists_seq_tendsto_ae
  obtain ⟨t, ht, h₂⟩ :=
    ((coarse_inMeasure (μ := μ) (X := T) hk).comp
      (hs.comp hr.tendsto_atTop)).exists_seq_tendsto_ae
  refine ⟨r ∘ t, tendsto_integral_of_dominated_convergence (fun _ => C)
    (fun n => hmeas (s (r (t n)))) (integrable_const C) ?_ ?_⟩
  · intro n
    filter_upwards [hmem] with ω hω using hC _ (hω _)
  · filter_upwards [hmem, h₁, h₂, hcK.condExp_mem hm hX hK.isClosed hKX,
      hcL.condExp_mem hk hT hL.isClosed hLT] with ω hω hx hy hkm hlk
    exact (hf (μ[X | m] ω, μ[T | k] ω) ⟨hkm, hlk⟩).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨(hx.comp ht.tendsto_atTop).prodMk_nhds hy,
        Eventually.of_forall fun _ => hω _⟩)

end Labels

section FiniteInputs

open scoped MeasureTheory

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [MeasurableSpace κ] [MeasurableSingletonClass κ]
    [IsFiniteMeasure μ] {A : Ω → ι} {B : Ω → κ}

/-- Vector of all singleton indicators for an input letter. -/
def atom (i : ι) : ι → ℝ := Pi.single i 1

/-- All distributions on the alphabet, represented as mixtures of point masses. -/
def simplex (ι : Type*) [Fintype ι] [DecidableEq ι] : Set (ι → ℝ) :=
  convexHull ℝ (Set.range (atom (ι := ι)))

private theorem atom_integrable (hA : Measurable A) : Integrable (atom ∘ A) μ :=
  Integrable.of_finite.comp_measurable hA

/-- Each component is the conditional probability of the corresponding letter. -/
theorem atom_condExp (hA : Measurable A) (i : ι) :
    (fun ω => μ[atom ∘ A | m] ω i) =ᵐ[μ]
      μ[({ω | A ω = i}.indicator fun _ => (1 : ℝ)) | m] := by
  let T : (ι → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have he : T ∘ (atom ∘ A) = {ω | A ω = i}.indicator (fun _ => (1 : ℝ)) := by
    funext ω
    change atom (A ω) i = _
    simp [atom, Pi.single_apply, Set.indicator, eq_comm]
  rw [← he]
  exact T.comp_condExp_comm (atom_integrable hA)

/-- Finite-label reduction for a continuous cost of two conditional input
distributions. The two alphabets and the two old labels can be different. -/
theorem finite_label_limit (hm : m ≤ mΩ) (hk : k ≤ mΩ)
    (hA : Measurable A) (hB : Measurable B)
    {f : (ι → ℝ) × (κ → ℝ) → ℝ} (hf : ContinuousOn f (simplex ι ×ˢ simplex κ)) :
    Tendsto (fun n => ∫ ω, f (μ[atom ∘ A | coarse μ m (atom ∘ A) n] ω,
      μ[atom ∘ B | coarse μ k (atom ∘ B) n] ω) ∂μ) atTop
      (𝓝 (∫ ω, f (μ[atom ∘ A | m] ω, μ[atom ∘ B | k] ω) ∂μ)) := by
  refine tendsto_coarse_pair hm hk (atom_integrable hA) (atom_integrable hB)
    ((Set.finite_range _).isCompact_convexHull ℝ)
    ((Set.finite_range _).isCompact_convexHull ℝ)
    (convex_convexHull _ _) (convex_convexHull _ _) ?_ ?_ hf
  · filter_upwards with ω using subset_convexHull _ _ (Set.mem_range_self (A ω))
  · filter_upwards with ω using subset_convexHull _ _ (Set.mem_range_self (B ω))

end FiniteInputs

section Independence

variable {α β I J : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [mI : MeasurableSpace I] [mJ : MeasurableSpace J] [IsFiniteMeasure μ]
    {A : Ω → α} {B : Ω → β} {W : Ω → I} {V : Ω → J}

/-- Given any two label cells, the joint input law is the product of the
two individual cell laws. The identity also holds for null cells, with
Mathlib's zero-measure convention for conditioning there. -/
theorem conditional_product (hW : Measurable W) (hV : Measurable V)
    (hi : IndepFun (fun ω => (A ω, W ω)) (fun ω => (B ω, V ω)) μ)
    {s t : Set Ω} (hs : MeasurableSet[mI.comap W] s) (ht : MeasurableSet[mJ.comap V] t)
    {C : Set α} {D : Set β} (hC : MeasurableSet C) (hD : MeasurableSet D) :
    cond μ (s ∩ t) (A ⁻¹' C ∩ B ⁻¹' D) = cond μ s (A ⁻¹' C) * cond μ t (B ⁻¹' D) := by
  obtain ⟨U, hU, rfl⟩ := hs
  obtain ⟨R, hR, rfl⟩ := ht
  have hwv : IndepFun W V μ := hi.comp measurable_snd measurable_snd
  have hnum : μ ((W ⁻¹' U ∩ V ⁻¹' R) ∩ (A ⁻¹' C ∩ B ⁻¹' D)) =
      μ (W ⁻¹' U ∩ A ⁻¹' C) * μ (V ⁻¹' R ∩ B ⁻¹' D) := by
    rw [Set.inter_inter_inter_comm, Set.inter_comm (W ⁻¹' U), Set.inter_comm (V ⁻¹' R)]
    exact hi.measure_inter_preimage_eq_mul _ _ (hC.prod hU) (hD.prod hR)
  rw [cond_apply ((hW hU).inter (hV hR)), cond_apply (hW hU), cond_apply (hV hR),
    hwv.measure_inter_preimage_eq_mul U R hU hR, hnum,
    ENNReal.mul_inv (.inr (measure_ne_top μ _)) (.inl (measure_ne_top μ _))]
  exact mul_mul_mul_comm _ _ _ _

/-- Each pair of positive-mass cells from the coarsenings leaves the users
independent. In particular take X and T here to be the indicator vectors
of A and B in the finite-input result. -/
theorem independent_given_cells {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]
    {T : Ω → F} (hW : Measurable W) (hV : Measurable V)
    (hi : IndepFun (fun ω => (A ω, W ω)) (fun ω => (B ω, V ω)) μ)
    {s t : Set Ω} {n : ℕ}
    (hs : MeasurableSet[coarse μ (mI.comap W) X n] s)
    (ht : MeasurableSet[coarse μ (mJ.comap V) T n] t)
    (hμs : μ s ≠ 0) (hμt : μ t ≠ 0) : IndepFun A B (cond μ (s ∩ t)) := by
  have hs' : MeasurableSet[mI.comap W] s := coarse_le (μ := μ) (X := X) n s hs
  have ht' : MeasurableSet[mJ.comap V] t := coarse_le (μ := μ) (X := T) n t ht
  have h {C : Set α} {D : Set β} (hC : MeasurableSet C) (hD : MeasurableSet D) :=
    conditional_product hW hV hi hs' ht' hC hD
  have hps : IsProbabilityMeasure (cond μ s) := cond_isProbabilityMeasure hμs
  have hpt : IsProbabilityMeasure (cond μ t) := cond_isProbabilityMeasure hμt
  refine indepFun_iff_measure_inter_preimage_eq_mul.mpr fun C D hC hD => ?_
  have h₁ := h hC MeasurableSet.univ
  have h₂ := h MeasurableSet.univ hD
  simp only [Set.preimage_univ, Set.inter_univ, Set.univ_inter, measure_univ,
    mul_one, one_mul] at h₁ h₂
  rw [h hC hD, h₁, h₂]

end Independence
end Letters.Quantize
