import Six.OutputSecondCombine

/-! Conditional entropy for an actual posterior table. The classes
may have different index spaces. Their conditional divergences and
second moments are integrated with respect to the observed side law. -/

noncomputable section
namespace Six.OutputSecond
open Letters Letters.Channel GaussianInputs MeasureTheory ProbabilityTheory InformationTheory Real
open scoped ENNReal ProbabilityTheory

variable {Ω U : Type} [MeasurableSpace Ω] [MeasurableSpace U] {m : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ] {S : Ω → U} {X : Ω → Space m}
    {g q : ℝ}

private theorem disintegrate_power (hs : Measurable S) (hx : Measurable X)
    (hx' : MemLp X 2 μ) :
    let M := fun z => ∫ y, ‖y‖^2 ∂condDistrib X S μ z
    Integrable M (μ.map S) ∧ (∫ z, M z ∂μ.map S) = ∫ z, ‖X z‖^2 ∂μ := by
  intro M
  let : IsProbabilityMeasure (μ.map S) :=
    (Measure.isProbabilityMeasure_map_iff hs.aemeasurable).mpr inferInstance
  let f := fun z : U × Space m => ‖z.2‖^2
  have hf : Measurable f := by unfold f; fun_prop
  have hm := compProd_map_condDistrib hs.aemeasurable (hx.aemeasurable (μ := μ))
  have hi : Integrable f ((μ.map S) ⊗ₘ condDistrib X S μ) := by
    rw [hm,integrable_map_measure hf.aestronglyMeasurable (hs.prodMk hx).aemeasurable]
    exact hx'.norm.integrable_sq
  have h := ((Measure.integrable_compProd_iff hi.1).mp hi).2
  have hn (z : U × Space m) : ‖f z‖ = f z := Real.norm_of_nonneg (sq_nonneg _)
  simp_rw [hn] at h
  have he := Measure.integral_compProd hi
  rw [hm,integral_map (hs.prodMk hx).aemeasurable hf.aestronglyMeasurable] at he
  exact ⟨h,he.symm⟩

private theorem disintegrate_divergence (q : ℝ) (hs : Measurable S) (hx : Measurable X)
    (hk : conditionalKL μ X S q ≠ ∞) :
    let J := fun z => (klDiv (condDistrib X S μ z) (normal m q)).toReal
    Integrable J (μ.map S) ∧
      (∫ z, J z ∂μ.map S) = (conditionalKL μ X S q).toReal := by
  intro J
  let : IsProbabilityMeasure (μ.map S) :=
    (Measure.isProbabilityMeasure_map_iff hs.aemeasurable).mpr inferInstance
  have he := LowDisintegrate.observed_chain μ (μ.map S) (normal m q) hs hx
  rw [klDiv_self,zero_add] at he
  have h : conditionalKL μ X S q = ∫⁻ z, klDiv (condDistrib X S μ z) (normal m q) ∂μ.map S :=
    (flip_given μ (normal m q) hs hx).symm.trans he
  have hm : Measurable (fun z => klDiv (condDistrib X S μ z) (normal m q)) :=
    FineBlock.measurable_kl (condDistrib X S μ) (Kernel.const U (normal m q))
  have hf := h.symm.trans_ne hk
  exact ⟨integrable_toReal_of_lintegral_ne_top hm.aemeasurable hf,
    (integral_toReal hm.aemeasurable (ae_lt_top hm hf)).trans (congrArg ENNReal.toReal h.symm)⟩

theorem posterior_entropy (p : U → Word m) (hg : 0 < g) (hq : 0 < q)
    (hs : Measurable S) (hx : Measurable X) (hx' : MemLp X 2 μ)
    (hk : conditionalKL μ X S q ≠ ∞)
    (hp : ∀ᵐ s ∂μ.map S, condDistrib X S μ s = (p s).law g) :
    Integrable (fun z => (p z).H g) (μ.map S) ∧
    conditionalH μ X S q = ∫ z, (p z).H g ∂μ.map S := by
  let : IsProbabilityMeasure (μ.map S) :=
    (Measure.isProbabilityMeasure_map_iff hs.aemeasurable).mpr inferInstance
  let M := fun z => ∫ y, ‖y‖^2 ∂condDistrib X S μ z
  let J := fun z => (klDiv (condDistrib X S μ z) (normal m q)).toReal
  obtain ⟨hi,hM⟩ := disintegrate_power μ hs hx hx'
  obtain ⟨hj,hJ⟩ := disintegrate_divergence μ q hs hx hk
  have he : (fun z => (p z).H g) =ᵐ[μ.map S] fun z =>
      (m * log q - m) + M z / q - 2*J z := by
    filter_upwards [hp] with z hz
    unfold M J
    rw [hz,(p z).law_moment hg.le]
    have h := (p z).D_eq hg hq
    unfold Word.D at h
    linarith only [h]
  have h₀ := (integrable_const (μ := μ.map S) ((m:ℝ)*log q - m)).fun_add (hi.div_const q)
  refine ⟨(h₀.sub (hj.const_mul 2)).congr he.symm,?_⟩
  rw [integral_congr_ae he,integral_sub h₀ (hj.const_mul 2),
    integral_add (integrable_const _) (hi.div_const q),integral_const,
    probReal_univ,one_smul,integral_div,integral_const_mul]
  rw [hM,hJ,conditionalH]
  ring

end Six.OutputSecond
