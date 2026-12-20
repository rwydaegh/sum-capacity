import Letters.ListInformation

/-! Marginal channel law and the second sender's own-message bound.
The output noise includes the first input, which is Gaussian before
revealing its common word. We retain the public list and the index. -/
noncomputable section

namespace Letters.ListChannel
open MeasureTheory ProbabilityTheory InformationTheory GaussianList ListIndex Real
open Comparison IndexRate MarkedRows
open scoped ENNReal

variable {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {a p q g σ τ : ℝ} {X : Ω → E}

theorem scale (hp : 0 < p) (ha : a ≠ 0) (hx : HasLaw X (gaussian E p) μ) :
    HasLaw (fun ω => a • X ω) (gaussian E (a^2*p)) μ := by
  have hm : AEMeasurable (fun ω => a • X ω) μ := hx.aemeasurable.const_smul _
  have hu : 0 < a^2*p := by positivity
  let : IsProbabilityMeasure (gaussian E (a^2*p)) := gaussian_probability hu
  let : IsProbabilityMeasure (μ.map (fun ω => a • X ω)) :=
    (Measure.isProbabilityMeasure_map_iff hm).2 inferInstance
  refine ⟨hm, Measure.ext_of_charFun ?_⟩
  funext t
  rw [charFun_map_smul_comp hx.aemeasurable a, hx.map_eq, charFun_gaussian hp,
    charFun_gaussian hu, norm_smul,Real.norm_eq_abs, ← Complex.ofReal_pow (|a| * ‖t‖),
    mul_pow, sq_abs]
  push_cast
  congr 1
  ring

def background (p a σ : ℝ) (X : Ω → E) (ω : Ω × E) :=
  (σ / √(1+a^2*p)) • (a • X ω.1 + ω.2)

theorem white (hp : 0 < p) (ha : a ≠ 0) (hσ : σ^2 = 1)
    (hx : HasLaw X (gaussian E p) μ) (hm : Measurable X) :
    MeasurePreserving (background p a σ X) (μ.prod (stdGaussian E)) (stdGaussian E) := by
  have hu : 0 < a^2*p := by positivity
  have hσ' : σ ≠ 0 := by intro h; rw [h] at hσ; norm_num at hσ
  have h₁ : HasLaw (fun ω : Ω × E => a • X ω.1) (gaussian E (a^2*p))
      (μ.prod (stdGaussian E)) := (scale hp ha hx).fun_comp measurePreserving_fst.hasLaw
  have h₂ : HasLaw Prod.snd (gaussian E 1) (μ.prod (stdGaussian E)) := by
    rw [gaussian_one]
    exact measurePreserving_snd.hasLaw
  have hi : IndepFun (fun ω : Ω × E => a • X ω.1) Prod.snd (μ.prod (stdGaussian E)) :=
    indepFun_prod (hm.const_smul _) measurable_id
  have h := scale (add_pos hu one_pos) (show σ / √(1+a^2*p) ≠ 0 by positivity)
    (Signals.combine hu one_pos h₁ h₂ hi)
  have he : (σ / √(1+a^2*p))^2*(a^2*p+1) = 1 := by
    rw [div_pow,hσ,sq_sqrt (by positivity),add_comm (a^2*p)]
    exact one_div_mul_cancel (by positivity)
  rw [he,gaussian_one] at h
  exact ⟨(((hm.comp measurable_fst).const_smul _).add measurable_snd).const_smul _, h.map_eq⟩

variable {ι : Type*} [MeasurableSpace ι] [Fintype ι] [MeasurableSingletonClass ι] [Nonempty ι]

abbrev Trial (ι Ω E : Type*) := (ι → E) × ι × Ω × E

def law (ι E : Type*) [Fintype ι] [MeasurableSpace ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] (μ : Measure Ω) :=
  (Measure.pi (fun _ : ι => stdGaussian E)).prod
    ((Fano.uniform ι).prod (μ.prod (stdGaussian E)))

def receive (a r : ℝ) (X : Ω → E) (ω : Trial ι Ω E) :=
  a • X ω.2.2.1 + r • ω.1 ω.2.1 + ω.2.2.2

def data (p a r σ : ℝ) (X : Ω → E) (ω : Trial ι Ω E) : ListIndex.Data ι E :=
  ((ω.1, (σ / √(1+a^2*p)) • receive a r X ω),ω.2.1)

omit [Nonempty ι] in
theorem output (hp : 0 < p) (ha : a ≠ 0) (hσ : σ^2 = 1) (r : ℝ)
    (hx : HasLaw X (gaussian E p) μ) (hm : Measurable X) :
    (law ι E μ).map (data p a r σ X) = full ι E (σ / √(1+a^2*p)*r) := by
  let f := Prod.map (id : (ι → E) → ι → E)
    (Prod.map (id : ι → ι) (background p a σ X))
  have h : MeasurePreserving f (law ι E μ) (source ι E) :=
    (MeasurePreserving.id _).prod ((MeasurePreserving.id _).prod (white hp ha hσ hx hm))
  have he : data (ι := ι) p a r σ X = keep (σ / √(1+a^2*p)*r) ∘ f := by
    funext ω
    rcases ω with ⟨v,j,ω,z⟩
    simp only [data,receive,Function.comp_apply,f,Prod.map_apply,id_eq,keep,
      observe,background,smul_add,smul_smul]
    rw [add_right_comm]
  rw [he,← Measure.map_map (measurable_keep _) h.measurable,h.map_eq]
  rfl

omit [Nonempty ι] in
theorem first_output (hp : 0 < p) (hq : 0 < q) (hg : 0 < g)
    (hx : HasLaw X (gaussian E p) μ) (hm : Measurable X) :
    (law ι E μ).map (data p 1 (√g*√q) 1 X) = full ι E (√(g*q/(1+p))) := by
  rw [output hp one_ne_zero (by norm_num) _ hx hm]
  congr 1
  rw [one_pow,one_mul,sqrt_div (mul_pos hg hq).le,sqrt_mul hg.le]
  ring

omit [Nonempty ι] in
theorem second_output (hp : 0 < p) (hq : 0 < q) (hg : 0 < g) (hσ : σ^2 = 1) (hτ : τ^2 = 1)
    (hx : HasLaw X (gaussian E p) μ) (hm : Measurable X) :
    (law ι E μ).map (data p (τ*√g) (σ*√q) σ X) = full ι E (√(q/(1+g*p))) := by
  have ht : τ ≠ 0 := by intro h; rw [h] at hτ; norm_num at hτ
  rw [output hp (by positivity) hσ _ hx hm]
  congr 1
  rw [mul_pow, hτ, sq_sqrt hg.le, one_mul, sqrt_div hq.le]
  have hu : 0 < √(1+g*p) := by positivity
  field_simp
  exact hσ

variable {W : Type*} [MeasurableSpace W]

theorem finite (ν : Measure (W × ι)) [IsProbabilityMeasure ν] :
    info ν (Fano.uniform ι) ≠ ∞ := by
  have h := klDiv_map_le (ν.map Prod.swap) (Fano.reference (ν.map Prod.swap))
    measurable_swap
  rw [Fano.reference,Measure.snd_map_swap,Measure.prod_swap,Measure.map_map
    measurable_swap measurable_swap] at h
  have he : (Prod.swap ∘ Prod.swap : W × ι → W × ι) = id := rfl
  rw [he,Measure.map_id] at h
  have hu := Fano.fano_ne_top (ν.map Prod.swap)
  rw [Fano.reference,Measure.snd_map_swap] at hu
  exact ne_top_of_le_ne_top hu h

/-- More side information at the second receiver does not reduce its rate.
The hypothesis identifies a projection of the augmented observation. -/
theorem conservative {k n : ℕ} (hg : 0 < g) (hn : 0 < n)
    (ν : Measure (W × Index k n)) [IsProbabilityMeasure ν]
    {f : W → (Index k n → Space n) × Space n} (hf : Measurable f)
    (he : ν.map (Prod.map f id) = full (Index k n) (Space n) (ListLoss.second g k n)) :
    (row g k n).b₂ ≤ 2 * (info ν (Fano.uniform (Index k n))).toReal / n := by
  let : Nonempty (Index k n) := ⟨⟨0,pow_pos hn (k-1)⟩⟩
  have hh := forget ν (Fano.uniform (Index k n)) hf
  rw [he] at hh
  rw [second_row hg k n hn]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono (finite ν) hh) (by positivity)) (by positivity)

/-- The extra observation can contain the entire first common word.
The map f retains the list and the second output after normalization. -/
theorem second_rate {k n : ℕ} (hg : 0 < g) (hn : 0 < n) (hσ : σ^2 = 1) (hτ : τ^2 = 1)
    {A : Ω → Space n} (ha : HasLaw A (gaussian (Space n) (P k n)) μ) (hm : Measurable A)
    (ν : Measure (W × Index k n)) [IsProbabilityMeasure ν]
    {f : W → (Index k n → Space n) × Space n} (hf : Measurable f)
    (he : ν.map (Prod.map f id) = (law (Index k n) (Space n) μ).map
      (data (P k n) (τ*√g) (σ*√(Q k n)) σ A)) :
    (row g k n).b₂ ≤ 2 * (info ν (Fano.uniform (Index k n))).toReal / n := by
  refine conservative hg hn ν hf (he.trans ?_)
  exact second_output (by unfold P; positivity) (by unfold Q; positivity) hg hσ hτ ha hm

end Letters.ListChannel
