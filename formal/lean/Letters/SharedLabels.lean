import Letters.Sender
import Letters.PrivateComparison
import Mathlib.Probability.Kernel.Composition.RadonNikodym

/-!
# Shared information when both observations retain their labels

Independence of the two label draws and the separate dependence of the
observation marginals on those labels imply that the mutual information
including labels is exactly the mean of the conditional mutual informations.
-/

noncomputable section

namespace Letters.SharedLabels

open MeasureTheory ProbabilityTheory InformationTheory Channel Real
open scoped ENNReal ProbabilityTheory

variable {n : ℕ}

section Observation
variable (u v : Sender n) (a g : ℝ)

/-- The normalized pair of observations at a fixed pair of labels. -/
def kernel : Kernel (u.W × v.W) (Space n × Space n) where
  toFun w := TargetUpper.observed (u.q w.1) (v.q w.2) u.X
    ((a / √(√g)) • v.X) (√(1 - √g))
  measurable' := measurable_of_finite _

theorem kernel_apply (w : u.W × v.W) :
    kernel u v a g w = TargetUpper.observed (u.q w.1) (v.q w.2) u.X
      ((a / √(√g)) • v.X) (√(1 - √g)) := rfl

instance kernel_markov : IsMarkovKernel (kernel u v a g) where
  isProbabilityMeasure w := by rw [kernel_apply]; infer_instance

/-- Each observation includes the label of its own sender. -/
def observed : Measure ((u.W × Space n) × (v.W × Space n)) :=
  ((u.r.dist.prod v.r.dist) ⊗ₘ kernel u v a g).map
    (fun w => ((w.1.1, w.2.1), (w.1.2, w.2.2)))

instance observed_probability : IsProbabilityMeasure (observed u v a g) :=
  (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance

end Observation


section LabelInformation

variable {L T : Type*} [MeasurableSpace L] [MeasurableSpace T]
    [MeasurableSpace.CountableOrCountablyGenerated L T]

/-- With the same distribution of disclosed labels in both experiments,
the divergence is exactly the mean of the conditional divergences. -/
theorem conditional_kl (μ : Measure L) [IsProbabilityMeasure μ]
    (K R : Kernel L T) [IsMarkovKernel K] [IsMarkovKernel R]
    (h : ∀ l, K l ≪ R l) :
    klDiv (μ ⊗ₘ K) (μ ⊗ₘ R) = ∫⁻ l, klDiv (K l) (R l) ∂μ := by
  have ha : μ ⊗ₘ K ≪ μ ⊗ₘ R := Measure.AbsolutelyContinuous.compProd_right (ae_of_all _ h)
  rw [klDiv_eq_lintegral_klFun_of_ac ha, Measure.lintegral_compProd (by fun_prop)]
  refine lintegral_congr_ae ?_
  filter_upwards [Measure.ae_ae_of_ae_compProd (rnDeriv_measure_compProd_right μ K R)]
      with l hl
  rw [klDiv_eq_lintegral_klFun_of_ac (h l)]
  refine lintegral_congr_ae ?_
  filter_upwards [hl, Kernel.rnDeriv_eq_rnDeriv_measure (κ := K) (η := R) (a := l)]
    with t ht ht'
  rw [ht, ht']

end LabelInformation


section Product

variable {I J E F : Type} [MeasurableSpace I] [MeasurableSpace J]
    [MeasurableSpace E] [MeasurableSpace F]
    [Fintype I] [Fintype J] [MeasurableSingletonClass I] [MeasurableSingletonClass J]
    (μ : Measure I) (ν : Measure J) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (K : Kernel (I × J) (E × F)) [IsMarkovKernel K]

private def group (w : (I × J) × E × F) := ((w.1.1,w.2.1),(w.1.2,w.2.2))

omit [Fintype I] [Fintype J] [MeasurableSingletonClass I] [MeasurableSingletonClass J] in
private theorem group_meas :
    Measurable (group : (I × J) × E × F → (I × E) × (J × F)) := by
  unfold group
  fun_prop

private def grouped := ((μ.prod ν) ⊗ₘ K).map group

variable (A : I → Measure E) (B : J → Measure F)

omit [MeasurableSingletonClass J] [IsProbabilityMeasure μ] in
private theorem fst_event (h : ∀ i j, (K (i,j)).fst = A i)
    {s : Set (I × E)} (hs : MeasurableSet s) :
    (grouped μ ν K).fst s = ∫⁻ i, A i (Prod.mk i ⁻¹' s) ∂μ := by
  rw [Measure.fst_apply hs, grouped, Measure.map_apply group_meas (hs.preimage measurable_fst),
    Measure.compProd_apply ((hs.preimage measurable_fst).preimage group_meas)]
  have he (w : I × J) : K w (Prod.mk w ⁻¹' group ⁻¹' Prod.fst ⁻¹' s) =
      A w.1 (Prod.mk w.1 ⁻¹' s) := by
    rw [← h w.1 w.2, Measure.fst_apply (hs.preimage measurable_prodMk_left)]
    rfl
  simp_rw [he]
  have hm : Measurable (fun i => A i (Prod.mk i ⁻¹' s)) := measurable_of_finite _
  rw [← lintegral_map hm measurable_fst, ← Measure.fst, Measure.fst_prod]

omit [MeasurableSingletonClass I] [IsProbabilityMeasure ν] in
private theorem snd_event (h : ∀ i j, (K (i,j)).snd = B j)
    {s : Set (J × F)} (hs : MeasurableSet s) :
    (grouped μ ν K).snd s = ∫⁻ j, B j (Prod.mk j ⁻¹' s) ∂ν := by
  rw [Measure.snd_apply hs, grouped, Measure.map_apply group_meas (hs.preimage measurable_snd),
    Measure.compProd_apply ((hs.preimage measurable_snd).preimage group_meas)]
  have he (w : I × J) : K w (Prod.mk w ⁻¹' group ⁻¹' Prod.snd ⁻¹' s) =
      B w.2 (Prod.mk w.2 ⁻¹' s) := by
    rw [← h w.1 w.2, Measure.snd_apply (hs.preimage measurable_prodMk_left)]
    rfl
  simp_rw [he]
  have hm : Measurable (fun j => B j (Prod.mk j ⁻¹' s)) := measurable_of_finite _
  rw [← lintegral_map hm measurable_snd, ← Measure.snd, Measure.snd_prod]

private def independent : Kernel (I × J) (E × F) where
  toFun w := (A w.1).prod (B w.2)
  measurable' := measurable_of_finite _

variable [∀ i, IsProbabilityMeasure (A i)] [∀ j, IsProbabilityMeasure (B j)]

private instance independent_markov : IsMarkovKernel (independent A B) where
  isProbabilityMeasure w := by
    change IsProbabilityMeasure ((A w.1).prod (B w.2))
    infer_instance

private theorem product_reference (ha : ∀ i j, (K (i,j)).fst = A i)
    (hb : ∀ i j, (K (i,j)).snd = B j) :
    (grouped μ ν K).fst.prod (grouped μ ν K).snd = grouped μ ν (independent A B) := by
  let : IsProbabilityMeasure (grouped μ ν K) :=
    (Measure.isProbabilityMeasure_map_iff group_meas.aemeasurable).mpr inferInstance
  refine Measure.prod_eq fun s t hs ht => ?_
  rw [fst_event μ ν K A ha hs, snd_event μ ν K B hb ht, grouped,
    Measure.map_apply group_meas (hs.prod ht),
    Measure.compProd_apply ((hs.prod ht).preimage group_meas)]
  change (∫⁻ w, (A w.1).prod (B w.2)
    ((Prod.mk w.1 ⁻¹' s) ×ˢ (Prod.mk w.2 ⁻¹' t)) ∂μ.prod ν) = _
  simp_rw [Measure.prod_prod]
  exact lintegral_prod_mul
    (measurable_of_finite (fun i => A i (Prod.mk i ⁻¹' s))).aemeasurable
    (measurable_of_finite (fun j => B j (Prod.mk j ⁻¹' t))).aemeasurable



omit [Fintype I] [Fintype J] [MeasurableSingletonClass I] [MeasurableSingletonClass J] in
private theorem kl_group {P Q : Measure ((I × J) × E × F)}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    klDiv (P.map group) (Q.map group) = klDiv P Q := by
  refine le_antisymm (klDiv_map_le P Q group_meas) ?_
  have h := klDiv_map_le (P.map group) (Q.map group) group_meas
  rw [Measure.map_map group_meas group_meas, Measure.map_map group_meas group_meas,
    show (group ∘ group : (I × J) × E × F → (I × J) × E × F) = id by rfl,
    Measure.map_id, Measure.map_id] at h
  exact h

private theorem grouped_kl (ha : ∀ i j, (K (i,j)).fst = A i)
    (hb : ∀ i j, (K (i,j)).snd = B j)
    (hf : ∀ i j, klDiv (K (i,j)) ((A i).prod (B j)) ≠ ∞) :
    let M := grouped μ ν K
    klDiv M (M.fst.prod M.snd) ≠ ∞ ∧ (klDiv M (M.fst.prod M.snd)).toReal =
      ∫ w, (klDiv (K w) ((A w.1).prod (B w.2))).toReal ∂μ.prod ν := by
  dsimp only
  rw [product_reference μ ν K A B ha hb, grouped, grouped, kl_group]
  have hac (w : I × J) : K w ≪ independent A B w := (klDiv_ne_top_iff.mp (hf w.1 w.2)).1
  rw [conditional_kl _ _ _ hac]
  let f (w : I × J) := klDiv (K w) ((A w.1).prod (B w.2))
  have hi : Integrable (fun w => (f w).toReal) (μ.prod ν) := Integrable.of_finite
  have he : ENNReal.ofReal (∫ w, (f w).toReal ∂μ.prod ν) = ∫⁻ w, f w ∂μ.prod ν := by
    rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => ENNReal.toReal_nonneg)]
    exact lintegral_congr fun w => ENNReal.ofReal_toReal (hf w.1 w.2)
  change (∫⁻ w, f w ∂μ.prod ν) ≠ ∞ ∧ (∫⁻ w, f w ∂μ.prod ν).toReal = _
  rw [← he, ENNReal.toReal_ofReal (integral_nonneg fun _ => ENNReal.toReal_nonneg)]
  exact ⟨ENNReal.ofReal_ne_top, rfl⟩

end Product


section Gaussian

open InformationDerivative

variable (u v : Sender n) (a : ℝ) {g : ℝ}

/-- The correlation at the central comparison is strictly below one.
The statement includes the endpoint `g = 1`. -/
private theorem central_range (hg : 1/4 ≤ g) (hg' : g ≤ 1) :
    √(1 - √g) ∈ Set.Ico (0 : ℝ) 1 ∧ 1 - √(1 - √g) ^ 2 = √g := by
  have hp := Real.sqrt_pos.mpr (show 0 < g by linarith)
  have h₁ : √g ≤ 1 := by nlinarith [Real.sq_sqrt (show 0 ≤ g by linarith)]
  have ht := Real.sq_sqrt (sub_nonneg.mpr h₁)
  exact ⟨⟨sqrt_nonneg _, by nlinarith⟩, by linarith⟩

/-- At the central comparison, keeping both labels incurs exactly the
weighted conditional information. The two alphabets may have zero masses. -/
theorem kl_observed (hg : 1/4 ≤ g) (hg' : g ≤ 1) :
    let M := observed u v a g
    klDiv M (M.fst.prod M.snd) ≠ ∞ ∧ (klDiv M (M.fst.prod M.snd)).toReal =
      ∑ i, u.r.prob i * ∑ j, v.r.prob j *
        PrivateComparison.shared (u.q i) (v.q j) u.X v.X a g := by
  let K := kernel u v a g
  let X := √(√g) • u.X
  let Y := √(√g) • ((a / √(√g)) • v.X)
  let A (i : u.W) := InformationDerivative.output (u.q i) X
  let B (j : v.W) := InformationDerivative.output (v.q j) Y
  let : ∀ i, IsProbabilityMeasure (A i) := fun _ => output_probability _ _
  let : ∀ j, IsProbabilityMeasure (B j) := fun _ => output_probability _ _
  obtain ⟨hr, he⟩ := central_range hg hg'
  have hm (i : u.W) (j : v.W) : (K (i,j)).fst = A i ∧ (K (i,j)).snd = B j := by
    have hh := TargetUpper.observed_marginals (u.q i) (v.q j) u.X ((a / √(√g)) • v.X) hr
    rw [he] at hh
    exact hh
  have hk (i : u.W) (j : v.W) : klDiv (K (i,j)) ((A i).prod (B j)) ≠ ∞ ∧
      (klDiv (K (i,j)) ((A i).prod (B j))).toReal =
        PrivateComparison.shared (u.q i) (v.q j) u.X v.X a g := by
    rw [← (hm i j).1, ← (hm i j).2]
    exact PrivateComparison.shared_kl (u.q i) (v.q j) u.X v.X a hg hg'
  obtain ⟨hf, hh⟩ := grouped_kl u.r.dist v.r.dist K A B (fun i j => (hm i j).1)
    (fun i j => (hm i j).2) (fun i j => (hk i j).1)
  refine ⟨hf, hh.trans ?_⟩
  rw [integral_prod _ Integrable.of_finite]
  simp only [Entropy.Law.integral_dist, smul_eq_mul, fun i j => (hk i j).2]



private theorem central_precision (hg : 1/4 ≤ g) :
    TwoObservations.initial g 0 = √(√g) ∧ TwoObservations.target g 0 = √(1 - √g) := by
  have he : exp (-(Price.L g)/2) = √g :=
    (sq_eq_sq₀ (exp_pos _).le (sqrt_nonneg _)).mp
      ((TwoObservations.center_sq (show 0 < g by linarith)).trans
        (sq_sqrt (by linarith : 0 ≤ g)).symm)
  constructor
  · have hi : 0 ≤ TwoObservations.initial g 0 := (exp_pos _).le
    apply (sq_eq_sq₀ hi (sqrt_nonneg _)).mp
    rw [TwoObservations.initial_sq, TwoObservations.z, sub_zero, ← neg_div,
      he, sq_sqrt (sqrt_nonneg _)]
  · rw [TwoObservations.target, TwoObservations.x, add_zero, ← neg_div, he]

/-- At offset zero the general comparison and the direct central
calculation use exactly the same observations. -/
theorem sharedAt_zero (hg : 1/4 ≤ g) (hg' : g ≤ 1) (i : u.W) (j : v.W) :
    PrivateComparison.sharedAt (u.q i) (v.q j) u.X v.X a g 0 =
      PrivateComparison.shared (u.q i) (v.q j) u.X v.X a g := by
  obtain ⟨hi, ht⟩ := central_precision hg
  rw [PrivateComparison.sharedAt, PrivateComparison.jointAt, hi, ht,
    (central_range hg hg').2, PrivateComparison.shared]

theorem kl_observed_at (hg : 1/4 ≤ g) (hg' : g ≤ 1) :
    let M := observed u v a g
    klDiv M (M.fst.prod M.snd) ≠ ∞ ∧ (klDiv M (M.fst.prod M.snd)).toReal =
      ∑ i, u.r.prob i * ∑ j, v.r.prob j *
        PrivateComparison.sharedAt (u.q i) (v.q j) u.X v.X a g 0 := by
  simp_rw [sharedAt_zero u v a hg hg']
  exact kl_observed u v a hg hg'

end Gaussian

end Letters.SharedLabels

