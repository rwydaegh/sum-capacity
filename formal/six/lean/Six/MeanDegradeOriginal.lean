import Six.MeanDegradePartner
import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-! Arrange all three independent noises of the physical experiment.
The two additions on the pilot stay independent of the clean signals
and the high observation, including after the partners are sampled. -/

noncomputable section
namespace Six.MeanDegrade

open MeasureTheory ProbabilityTheory Letters.Channel GaussianInputs Real SyncJoin HeatBlocks
  CostLow Comparison TerminalRows
open scoped ENNReal

section Pull
variable {Ω Ξ α β : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ν : Measure Ξ}
    {ρ : Measure β} [IsProbabilityMeasure ρ]
    {U : Ξ → Ω} {B : Ω → α} {N : Ω → β}

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ρ] in
theorem independent_lift (hu : MeasurePreserving U ν μ)
    (h : MeasurePreserving (fun z => (B z,N z)) μ ((μ.map B).prod ρ)) :
    MeasurePreserving (fun z => (B (U z),N (U z))) ν ((ν.map (B ∘ U)).prod ρ) := by
  rw [← Measure.map_map h.measurable.fst hu.measurable,hu.map_eq]
  exact h.comp hu

end Pull

section Fresh
variable {Ω α : Type} [MeasurableSpace Ω] [MeasurableSpace α]
    {a c l h r : ℕ} (μ : Measure Ω) [IsProbabilityMeasure μ]
    {K : Measure (Space c)} {L : Measure (Space h)} (H : Measure (Space r))
    [IsProbabilityMeasure K] [IsProbabilityMeasure L] [IsProbabilityMeasure H]
    {S : Measure (Space a)} {T : Measure (Space l)}
    [IsProbabilityMeasure S] [IsProbabilityMeasure T]
    {A : Space c → Space a} {V : Space h → Space l} {F : Ω × Space r → α}

local notation "M" => Measure.prod μ (Measure.prod (Measure.prod K H) L)

omit [IsProbabilityMeasure S] [IsProbabilityMeasure T] in
theorem original_product (ha : MeasurePreserving A K S) (hv : MeasurePreserving V L T)
    (hf : Measurable F) :
    MeasurePreserving (fun z => (F (z.1,z.2.1.2),V z.2.2,A z.2.1.1))
      M (((M).map (fun z => F (z.1,z.2.1.2))).prod (T.prod S)) := by
  have hr : MeasurePreserving (fun z => (z.1.2,z.2,z.1.1)) ((K.prod H).prod L)
      (H.prod (L.prod K)) :=
    ((MeasurePreserving.id H).prod Measure.measurePreserving_swap).comp
      ((measurePreserving_prodAssoc H K L).comp
        (Measure.measurePreserving_swap.prod (MeasurePreserving.id L)))
  have hp := ((measurePreserving_prodAssoc μ H (L.prod K)).symm MeasurableEquiv.prodAssoc).comp
    ((MeasurePreserving.id μ).prod hr)
  have he : MeasurePreserving F (μ.prod H) ((M).map (fun z => F (z.1,z.2.1.2))) := by
    have hh := measurePreserving_fst.comp hp
    refine ⟨hf,?_⟩
    rw [← hh.map_eq,Measure.map_map hf hh.measurable]
    rfl
  exact (he.prod (hv.prod ha)).comp hp

end Fresh

section Moment
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {a c l h r : ℕ} (A : Space c ≃ₗᵢ[ℝ] Space a) (L : Space h ≃ₗᵢ[ℝ] Space l) (g : ℝ)
    {X : Ω → Space c × Space r} {U : Ω → Space h} {B : Ω → Space a × Space l}
    {R : Ω → Space l × Space a}

theorem gaussian_lp (S : Fin a → ℝ) :
    MemLp id 2 (gaussian (axes a) S) := by
  rw [memLp_two_iff_integrable_sq_norm measurable_id.aestronglyMeasurable,gaussian,
    integrable_map_measure (by fun_prop) (rootMap _ _).continuous.aemeasurable]
  exact (IsGaussian.memLp_two_id (μ := stdGaussian (Space a)) |>.continuousLinearMap_comp
    (rootMap (axes a) S)).norm.integrable_sq

omit [IsProbabilityMeasure μ] in
theorem clean_lp {t : ℝ} {S : Fin a → ℝ}
    (hi : MemLp X 2 μ) (hj : MemLp U 2 μ)
    (hp : MeasurePreserving R μ ((normal l t).prod (gaussian (axes a) S)))
    (he : ∀ z, (√g • A (X z).1,√g • L (U z)) = B z + (R z).swap) :
    MemLp B 2 μ := by
  have hn : MemLp id 2 (normal l t) :=
    (memLp_two_iff_integrable_sq_norm measurable_id.aestronglyMeasurable).mpr (normal_energy _ _)
  have h₁ := (gaussian_lp S).comp_measurePreserving (measurePreserving_snd.comp hp)
  have h₂ := hn.comp_measurePreserving (measurePreserving_fst.comp hp)
  have h₃ := (hi.fst.continuousLinearMap_comp A.toContinuousLinearEquiv.toContinuousLinearMap).const_smul (√g)
  have h₄ := (hj.continuousLinearMap_comp L.toContinuousLinearEquiv.toContinuousLinearMap).const_smul (√g)
  have hh : B = fun z => (√g • A (X z).1,√g • L (U z)) - (R z).swap :=
    funext fun z => (eq_sub_iff_add_eq.mpr (he z).symm)
  rw [hh]
  exact memLp_prod_iff.mpr ⟨h₃.sub h₁,h₄.sub h₂⟩

end Moment
end Six.MeanDegrade
