import Six.OutputErrorCoordinates

/-! # Conditional score tests on common probability spaces

Observable test functions may use independent auxiliary randomness.
One can also change the sample space while retaining the joint law.
-/

noncomputable section
namespace Six.OutputError

open Letters MeasureTheory ProbabilityTheory Real
open scoped ENNReal RealInnerProductSpace

variable {E Ω B Ξ C : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace Ω] [MeasurableSpace B] [MeasurableSpace Ξ] [MeasurableSpace C]
    {μ : Measure Ω} {ν : Measure Ξ} {V : Ω → B} {F Z : Ω → E}

/-- The two vectors agree when tested against every observable
square integrable field. -/
def Tests (μ : Measure Ω) (V : Ω → B) (F Z : Ω → E) : Prop :=
  ∀ G : B → E, Measurable G → MemLp (G ∘ V) 2 μ →
    (∫ z, ⟪F z,(G ∘ V) z⟫ ∂μ) = ∫ z, ⟪Z z,(G ∘ V) z⟫ ∂μ

omit [BorelSpace E] in
theorem Tests.forget (h : Tests μ V F Z) {T : B → C} (hT : Measurable T) :
    Tests μ (T ∘ V) F Z :=
  fun G hG hg => h (G ∘ T) (hG.comp hT) hg

variable [FiniteDimensional ℝ E]

theorem Tests.pull (h : Tests μ V F Z) (hV : Measurable V) (hf : MemLp F 2 μ)
    (hz : MemLp Z 2 μ) {T : Ξ → Ω} (hT : MeasurePreserving T ν μ) :
    Tests ν (V ∘ T) (F ∘ T) (Z ∘ T) := by
  intro G hG hg
  have hh : MemLp (G ∘ V) 2 μ := by
    rw [← hT.map_eq]
    exact (memLp_map_measure_iff (hG.comp hV).aestronglyMeasurable
      hT.measurable.aemeasurable).mpr hg
  exact (hT.hasLaw.integral_comp (Heat.pair_int hf hh).aestronglyMeasurable).trans
    ((h G hG hh).trans (hT.hasLaw.integral_comp (Heat.pair_int hz hh).aestronglyMeasurable).symm)

theorem Tests.product [SFinite μ] [IsProbabilityMeasure ν]
    (h : Tests μ V F Z) (hV : Measurable V) (hf : MemLp F 2 μ) (hz : MemLp Z 2 μ) :
    Tests (μ.prod ν) (fun z => (V z.1,z.2)) (F ∘ Prod.fst) (Z ∘ Prod.fst) := by
  intro G hG hg
  have h₁ : MemLp (F ∘ Prod.fst) 2 (μ.prod ν) := hf.comp_fst ν
  have h₂ : MemLp (Z ∘ Prod.fst) 2 (μ.prod ν) := hz.comp_fst ν
  rw [integral_prod_symm _ (Heat.pair_int h₁ hg),integral_prod_symm _ (Heat.pair_int h₂ hg)]
  refine integral_congr_ae ?_
  filter_upwards [hg.norm.integrable_sq.prod_left_ae] with w hw
  have hm : Measurable (fun b => G (b,w)) := hG.comp measurable_prodMk_right
  exact h _ hm ((memLp_two_iff_integrable_sq_norm (hm.comp hV).aestronglyMeasurable).mpr hw)

theorem two_tests {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {F S L : V} (hS : ⟪F,S⟫ = ⟪S,S⟫) (hL : ⟪F,L⟫ = ⟪S,L⟫) :
    ∃ W : Submodule ℝ V, ∃ _hW : W.HasOrthogonalProjection,
      L ∈ W ∧ W.starProjection F = S := by
  let W := Submodule.span ℝ ({S,L} : Set V)
  have : FiniteDimensional ℝ W := FiniteDimensional.span_of_finite ℝ (by simp)
  have hm : S ∈ W := Submodule.subset_span (by simp)
  have hn : L ∈ W := Submodule.subset_span (by simp)
  refine ⟨W,inferInstance,hn,Submodule.eq_starProjection_of_mem_of_inner_eq_zero hm ?_⟩
  intro z hz
  obtain ⟨a,b,rfl⟩ := Submodule.mem_span_pair.mp hz
  rw [inner_add_right,real_inner_smul_right,real_inner_smul_right,inner_sub_left,inner_sub_left,
    hS,hL,sub_self,sub_self,mul_zero,mul_zero,add_zero]

end Six.OutputError
