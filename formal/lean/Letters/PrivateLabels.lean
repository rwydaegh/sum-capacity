import Letters.FiniteChannel
import Letters.OutputDivergence
import Letters.PrivateComparison

/-! Average the two private information comparisons over the same pair of
labels. The two signal alphabets are finite initially. The labels can be
arbitrary throughout. -/

noncomputable section

namespace Letters.PrivateLabels

open MeasureTheory ProbabilityTheory Filter Channel
open scoped MeasureTheory Topology

variable {n : ℕ} {Ω Γ W : Type} [mΩ : MeasurableSpace Ω] [MeasurableSpace Γ]
    [mW : MeasurableSpace W] {μ : Measure Ω} {ν : Measure Γ}

/-- Integrability is recorded with each mean to justify the subtractions. -/
private def HasMean (μ : Measure Ω) (f : Ω → ℝ) (r : ℝ) : Prop :=
  Integrable f μ ∧ (∫ ω, f ω ∂μ) = r

namespace HasMean

variable {f h : Ω → ℝ} {r s : ℝ}

private theorem sub (hf : HasMean μ f r) (hh : HasMean μ h s) :
    HasMean μ (fun ω => f ω - h ω) (r - s) :=
  ⟨hf.1.sub hh.1, by rw [integral_sub hf.1 hh.1, hf.2, hh.2]⟩

private theorem mul (hf : HasMean μ f r) (c : ℝ) :
    HasMean μ (fun ω => c * f ω) (c * r) :=
  ⟨hf.1.const_mul c, by rw [integral_const_mul, hf.2]⟩

private theorem swap [SFinite μ] [SFinite ν] {F : Ω × Γ → ℝ} (hf : HasMean (μ.prod ν) F r) :
    HasMean (ν.prod μ) (fun w => F w.swap) r :=
  ⟨hf.1.swap, (integral_prod_swap F).trans hf.2⟩

end HasMean

section Atoms

variable {ι κ : Type} [Fintype ι] [Fintype κ]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [MeasurableSpace κ] [MeasurableSingletonClass κ]
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {L : Ω → W} {A : Ω → ι}

/-- The finite probability vector of one signal given its own label. -/
def weights (μ : Measure Ω) [IsProbabilityMeasure μ] (L : Ω → W) (A : Ω → ι)
    (ω : Ω) : Entropy.Law ι :=
  have : Nonempty ι := Nonempty.map A (nonempty_of_isProbabilityMeasure μ)
  Smoothed.law (condDistrib A L μ (L ω)) id

private theorem noise_eq (L : Ω → W) (A : Ω → ι) (ω : Ω) :
    Entropy.entropy (weights μ L A ω) (0 : ι → Space n) = OutputDivergence.noise n := by
  have : Nonempty ι := Nonempty.map A (nonempty_of_isProbabilityMeasure μ)
  unfold weights
  rw [← Smoothed.finite_entropy measurable_id]
  simp [Smoothed.entropy, Smoothed.density, OutputDivergence.noise]

open Quantize

/-- Pulling a sender's signal and label back to the product space preserves
its conditional probability vector almost everywhere. -/
private theorem weights_comp [DecidableEq ι] {f : Γ → Ω} (hf : MeasurePreserving f ν μ)
    (hL : Measurable L) (hA : Measurable A) :
    ν[atom ∘ (A ∘ f) | mW.comap (L ∘ f)] =ᵐ[ν] fun ω => (weights μ L A (f ω)).prob := by
  have : Nonempty ι := Nonempty.map A (nonempty_of_isProbabilityMeasure μ)
  have he : condDistrib (A ∘ f) (L ∘ f) ν = condDistrib A L μ := by
    rw [condDistrib, condDistrib]
    congr 1
    exact (Measure.map_map (hL.prodMk hA) hf.measurable).symm.trans
      (by rw [hf.map_eq])
  suffices hh : ∀ᵐ ω ∂ν, ∀ i, ν[atom ∘ (A ∘ f) | mW.comap (L ∘ f)] ω i =
      (weights μ L A (f ω)).prob i from hh.mono fun _ h => funext h
  refine ae_all_iff.mpr fun i => ?_
  have hc := condDistrib_ae_eq_condExp (μ := ν) (hL.comp hf.measurable)
    (hA.comp hf.measurable) (measurableSet_singleton i)
  rw [he] at hc
  filter_upwards [atom_condExp (μ := ν) (m := mW.comap (L ∘ f)) (hA.comp hf.measurable) i, hc]
    with ω ha hb
  simp only [weights, Smoothed.law, Measure.map_id]
  exact ha.trans hb.symm

private theorem mean_entropy [DecidableEq ι] (hL : Measurable L) (hA : Measurable A)
    (z : ι → Space n) (p : Ω → Entropy.Law ι)
    (h : μ[atom ∘ A | mW.comap L] =ᵐ[μ] fun ω => (p ω).prob) :
    HasMean μ (fun ω => Entropy.entropy (p ω) z) (Smoothed.entropyGiven μ L (z ∘ A)) := by
  have he : (fun ω => FiniteLabels.entropy z (μ[atom ∘ A | mW.comap L] ω)) =ᵐ[μ]
      fun ω => Entropy.entropy (p ω) z := by
    filter_upwards [h] with ω hw
    rw [hw, FiniteLabels.entropy_eq]
  refine ⟨(FiniteLabels.integrable_conditional hL.comap_le hA z).congr he, ?_⟩
  rw [entropyGiven_finite hL hA]
  exact integral_congr_ae he.symm

/-- The conditional joint law uses the two separate conditional weights. -/
theorem weights_joint [DecidableEq ι] [DecidableEq κ]
    (x y : Input n) {A : x.Ω → ι} {B : y.Ω → κ} (hA : Measurable A) (hB : Measurable B) :
    (x.μ.prod y.μ)[atom ∘ (fun ω => (A ω.1, B ω.2)) |
      MeasurableSpace.comap (fun ω => (x.label ω.1, y.label ω.2)) inferInstance] =ᵐ[x.μ.prod y.μ]
      fun ω => (ShiftLaw.mix (weights x.μ x.label A ω.1) (weights y.μ y.label B ω.2)).prob := by
  let M := x.space.comap (Prod.fst : x.Ω × y.Ω → x.Ω)
  let N := y.space.comap (Prod.snd : x.Ω × y.Ω → y.Ω)
  let : MeasurableSpace (x.Ω × y.Ω) := x.space.prod y.space
  have hi : Indep M N (x.μ.prod y.μ) :=
    indepFun_prod (μ := x.μ) (ν := y.μ) measurable_id measurable_id
  have hf : Measurable[M] (Prod.fst : x.Ω × y.Ω → x.Ω) := Measurable.of_comap_le le_rfl
  have hg : Measurable[N] (Prod.snd : x.Ω × y.Ω → y.Ω) := Measurable.of_comap_le le_rfl
  have hj := FiniteLabels.conditional_joint measurable_fst.comap_le measurable_snd.comap_le hi
    (x.measurable_label.comp hf).comap_le (y.measurable_label.comp hg).comap_le
    (hA.comp hf) (hB.comp hg)
  have he := MeasurableSpace.comap_prodMk (mβ := x.labelSpace) (mγ := y.labelSpace)
    (x.label ∘ (Prod.fst : x.Ω × y.Ω → x.Ω)) (y.label ∘ Prod.snd)
  rw [← he] at hj
  refine hj.symm.trans ?_
  filter_upwards [weights_comp (measurePreserving_fst (μ := x.μ) (ν := y.μ)) x.measurable_label hA,
    weights_comp (measurePreserving_snd (μ := x.μ) (ν := y.μ)) y.measurable_label hB] with ω h₁ h₂
  rw [h₁, h₂]
  rfl

private theorem mean_joint (x y : Input n) {A : x.Ω → ι} {B : y.Ω → κ}
    (hA : Measurable A) (hB : Measurable B) (z : ι × κ → Space n) :
    HasMean (x.μ.prod y.μ) (fun ω => Entropy.entropy
      (ShiftLaw.mix (weights x.μ x.label A ω.1) (weights y.μ y.label B ω.2)) z)
      (Smoothed.entropyGiven (x.μ.prod y.μ) (fun ω => (x.label ω.1, y.label ω.2))
        (fun ω => z (A ω.1, B ω.2))) := by
  classical
  exact mean_entropy ((x.measurable_label.comp measurable_fst).prodMk
    (y.measurable_label.comp measurable_snd)) ((hA.comp measurable_fst).prodMk
    (hB.comp measurable_snd)) z (fun ω => ShiftLaw.mix
      (weights x.μ x.label A ω.1) (weights y.μ y.label B ω.2)) (weights_joint x y hA hB)

open InformationDerivative

private theorem integrable_block (x y : Input n) {A : x.Ω → ι} {B : y.Ω → κ}
    (hA : Measurable A) (hB : Measurable B) (z : ι × κ → Pair.Space n) :
    Integrable (fun ω => Entropy.entropy
      (ShiftLaw.mix (weights x.μ x.label A ω.1) (weights y.μ y.label B ω.2)) z)
      (x.μ.prod y.μ) := by
  classical
  refine (FiniteLabels.integrable_conditional (μ := x.μ.prod y.μ)
    ((x.measurable_label.comp measurable_fst).prodMk (y.measurable_label.comp measurable_snd)).comap_le
    ((hA.comp measurable_fst).prodMk (hB.comp measurable_snd)) z).congr ?_
  filter_upwards [weights_joint x y hA hB] with ω hw
  exact (congrArg (FiniteLabels.entropy z) hw).trans (FiniteLabels.entropy_eq z _)

private theorem mean_single (x y : Input n) {B : y.Ω → κ} (hB : Measurable B)
    (z : κ → Space n) :
    HasMean (x.μ.prod y.μ) (fun ω => Entropy.entropy (weights y.μ y.label B ω.2) z)
      (Smoothed.entropyGiven (x.μ.prod y.μ) (fun ω => y.label ω.2)
        (fun ω => z (B ω.2))) := by
  classical
  exact mean_entropy (y.measurable_label.comp measurable_snd) (hB.comp measurable_snd) z
    (fun ω => weights y.μ y.label B ω.2)
    (weights_comp measurePreserving_snd y.measurable_label hB)

open OutputDivergence

open PrivateComparison (gain shared)

private theorem mean_gain (a b : ℝ) (x y : Input n) {A : x.Ω → ι} {B : y.Ω → κ}
    (hA : Measurable A) (hB : Measurable B) (X : ι → Space n) (Y : κ → Space n)
    (hx : x.X = X ∘ A) (hy : y.X = Y ∘ B) :
    HasMean (x.μ.prod y.μ) (fun ω =>
      gain (weights x.μ x.label A ω.1) (weights y.μ y.label B ω.2) X Y a b)
      (privateGain a b x y) := by
  have ho := mean_joint x y hA hB (fun ij => X ij.1 + a • Y ij.2)
  have hr := mean_single x y hB (a • Y)
  have ht := (mean_single y x hA (b • X)).swap
  have hz : HasMean (x.μ.prod y.μ) (fun ω => Entropy.entropy
      (weights x.μ x.label A ω.1) (0 : ι → Space n)) (noise n) := by
    simp only [PrivateLabels.noise_eq]
    exact ⟨integrable_const _, by rw [integral_const, probReal_univ, one_smul]⟩
  rw [privateGain, row, ← mul_sub]
  simp only [Channel.output, Channel.residual, hx, hy]
  exact ((ho.sub hr).sub (ht.sub hz)).mul _

/-- Shared term at the two observed labels in one receiver order. -/
def sharedAt (a g : ℝ) (x y : Input n) (A : x.Ω → ι) (B : y.Ω → κ)
    (X : ι → Space n) (Y : κ → Space n) (ω : x.Ω × y.Ω) :=
  shared (weights x.μ x.label A ω.1) (weights y.μ y.label B ω.2) X Y a g

theorem integrable_sharedAt (a g : ℝ) (x y : Input n) {A : x.Ω → ι} {B : y.Ω → κ}
    (hA : Measurable A) (hB : Measurable B) (X : ι → Space n) (Y : κ → Space n) :
    Integrable (sharedAt a g x y A B X Y) (x.μ.prod y.μ) := by
  let Z := (a / Real.sqrt (Real.sqrt g)) • Y
  let r := Real.sqrt (1 - Real.sqrt g)
  let z := blocks (fun i => ⇑(X i)) (fun j => ⇑(Z j)) (1 + r, 1 - r)
  have hx := ((mean_single y x hA (Real.sqrt (Real.sqrt g) • X)).swap.1).sub
    (mean_single y x hA 0).swap.1
  have hy := (mean_single x y hB (Real.sqrt (Real.sqrt g) • Z)).1.sub
    (mean_single x y hB 0).1
  have hj := (integrable_block x y hA hB z).sub (integrable_block x y hA hB 0)
  exact ((hx.add hy).sub (integrable_const ((n : ℝ) / 2 * Real.log (Real.sqrt g)))).sub hj

/-- At zero offset in the two-observation comparison the private gap
pays for both shared terms, averaged over the same pair of labels. -/
theorem comparison (x y : Input n) {A : x.Ω → ι} {B : y.Ω → κ}
    (hA : Measurable A) (hB : Measurable B) (X : ι → Space n) (Y : κ → Space n)
    (hx : x.X = X ∘ A) (hy : y.X = Y ∘ B) {a b g : ℝ} (ha : a ^ 2 = g) (hb : b ^ 2 = g)
    (hg : 1 / 4 ≤ g) (hg' : g ≤ 1) (hn : 0 < n) :
    2 / (n : ℝ) * ((∫ ω, sharedAt a g x y A B X Y ω ∂x.μ.prod y.μ) +
      (∫ ω, sharedAt b g y x B A Y X ω ∂y.μ.prod x.μ)) ≤ gap g a b x y := by
  have h₁ := mean_gain a b x y hA hB X Y hx hy
  have h₂ := (mean_gain b a y x hB hA Y X hy hx).swap
  have h₃ := integrable_sharedAt a g x y hA hB X Y
  have h₄ := (integrable_sharedAt b g y x hB hA Y X).swap
  have ht := (h₁.1.add h₂.1).add ((h₃.add h₄).const_mul (2 / (n : ℝ)))
  have he := integral_mono ht (integrable_const (Price.L g)) (fun ω =>
    PrivateComparison.comparison (weights x.μ x.label A ω.1) (weights y.μ y.label B ω.2)
      X Y ha hb hg hg' hn)
  rw [integral_add' (h₁.1.add h₂.1) ((h₃.add h₄).const_mul _), integral_add' h₁.1 h₂.1,
    h₁.2, h₂.2, integral_const_mul, integral_add' h₃ h₄, integral_const, probReal_univ,
    one_smul] at he
  rw [gap, ← sub_add_eq_sub_sub, le_sub_iff_add_le', ← integral_prod_swap
    (μ := y.μ) (ν := x.μ) (sharedAt b g y x B A Y X)]
  exact he

end Atoms

open OutputDivergence

/-- The shared terms are nonnegative for each pair of labels. -/
theorem finite_gap (x y : Input n) (hx : (Set.range x.X).Finite)
    (hy : (Set.range y.X).Finite) {a b g : ℝ} (ha : a ^ 2 = g) (hb : b ^ 2 = g)
    (hg : 1 / 4 ≤ g) (hg' : g ≤ 1) (hn : 0 < n) :
    0 ≤ gap g a b x y := by
  let _ := hx.fintype
  let _ := hy.fintype
  refine le_trans ?_ (comparison x y x.measurable_X.rangeFactorization
    y.measurable_X.rangeFactorization (fun i => i.val) (fun j => j.val)
    rfl rfl ha hb hg hg' hn)
  refine mul_nonneg (by positivity) (add_nonneg (integral_nonneg fun ω => ?_)
    (integral_nonneg fun ω => ?_))
  · exact PrivateComparison.shared_nonneg _ _ _ _ hg hg'
  · exact PrivateComparison.shared_nonneg _ _ _ _ hg hg'

theorem tendsto_privateGain (a b : ℝ) (x y : Input n) :
    Tendsto (fun k => privateGain a b (x.quantized k) (y.quantized k)) atTop
      (𝓝 (privateGain a b x y)) := by
  have hr : Tendsto (fun k => Channel.residual b (y.quantized k) (x.quantized k)) atTop
      (𝓝 (Channel.residual b y x)) := by
    simpa only [zero_smul, zero_add] using! Smoothed.quantized_combination
      (x.measurable_label.comp measurable_snd) (y.measurable_X.comp measurable_fst)
      (x.measurable_X.comp measurable_snd) (y.energy.comp_fst x.μ) (x.energy.comp_snd y.μ) 0 b
  exact (tendsto_quantized_row a x y true true).sub ((hr.sub_const _).const_mul _)

/-- The private gap is nonnegative for arbitrary finite-energy senders,
with arbitrary labels and either sign for each cross coefficient. -/
theorem gap_nonneg (x y : Input n) {a b g : ℝ} (ha : a ^ 2 = g) (hb : b ^ 2 = g)
    (hg : 1 / 4 ≤ g) (hg' : g ≤ 1) (hn : 0 < n) :
    0 ≤ gap g a b x y := by
  refine ge_of_tendsto' (((tendsto_privateGain a b x y).const_sub (Price.L g)).sub
    (tendsto_privateGain b a y x)) ?_
  intro k
  exact finite_gap (x.quantized k) (y.quantized k) (x.quantized_finite k) (y.quantized_finite k)
    ha hb hg hg' hn

end Letters.PrivateLabels
