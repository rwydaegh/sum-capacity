import Six.MeanDegradePartner
import Six.MeanDegradeVector

/-! The second source has zero mean and a finite second moment. Only
the original pair and the marginals of the two partners are needed. -/

noncomputable section
namespace Six.MeanDegrade

open MeasureTheory ProbabilityTheory Letters.Channel GaussianInputs Real SyncJoin HeatBlocks
  CostLow Comparison TerminalRows
open scoped ENNReal

variable {a l p c h r : ℕ} (e : Fin a ⊕ Fin l ≃ Fin p)
    (A : Space c ≃ₗᵢ[ℝ] Space a) (L : Space h ≃ₗᵢ[ℝ] Space l) (g : ℝ)
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → Space c × Space r} {U : Ω → Space h} {v t E : ℝ}
    (J : Joined μ X U v t E)

omit [IsProbabilityMeasure μ] in
theorem normal_center {n : ℕ} {f : Ω → Space n} {q : ℝ}
    (hf : MeasurePreserving f μ (normal n q)) :
    MemLp f 2 μ ∧ ∫ ω, f ω ∂μ = 0 := by
  have hn : MemLp id 2 (normal n q) :=
    (memLp_two_iff_integrable_sq_norm measurable_id.aestronglyMeasurable).mpr (normal_energy _ _)
  refine ⟨hn.comp_measurePreserving hf,
    (hf.hasLaw.integral_comp (f := id) measurable_id.aestronglyMeasurable).trans ?_⟩
  rw [normal,integral_map (by fun_prop) measurable_id.aestronglyMeasurable]
  simp only [id_eq]
  rw [integral_smul,integral_id_stdGaussian,smul_zero]

omit [IsProbabilityMeasure μ] in
theorem diff_lp (hx : Measurable X) (hu : Measurable U) (hg : 0 ≤ g) :
    MemLp (diff e A L g X U) 2 J.law := by
  have hp : Measurable (projection (m := h) X) := (hx.comp measurable_fst.fst).prodMk measurable_snd
  have hf : Measurable (fun z : (Space c × Space r) × Space c => ‖z.1.1 - z.2‖^2) := by fun_prop
  have hi : Integrable (fun z => ‖(X z.1.1).1 - z.2‖^2) J.law :=
    (integrable_map_measure hf.aestronglyMeasurable hp.aemeasurable).mp J.plan.finite
  rw [memLp_two_iff_integrable_sq_norm (diff_meas e A L g hx hu).aestronglyMeasurable]
  simp only [diff,arrange_sq e A L g hg]
  exact (hi.add J.low_integrable).const_mul g

theorem joined_center (hx : Measurable X) (hu : Measurable U)
    (hi : MemLp X 2 μ) (hj : MemLp U 2 μ)
    (hx₀ : ∫ ω, X ω ∂μ = 0) (hu₀ : ∫ ω, U ω ∂μ = 0) :
    (∫ ω, diff e A L g X U ω ∂J.law) = 0 ∧ (∫ ω, warm X ω ∂J.law) = 0 := by
  let : IsProbabilityMeasure (μ.map X) :=
    (Measure.isProbabilityMeasure_map_iff hx.aemeasurable).mpr inferInstance
  have hn : MeasurePreserving Prod.snd J.law (normal c v) :=
    (measurePreserving_snd (μ := (μ.map X).snd) (ν := normal c v)).comp (measurePreserving_fst.comp J.product)
  have hm : MeasurePreserving (fun z => z.1.2) J.law (normal h t) :=
    (measurePreserving_snd (μ := (μ.map X).snd.prod (normal c v)) (ν := normal h t)).comp J.product
  obtain ⟨hn₁,hn₀⟩ := normal_center hn
  obtain ⟨hm₁,hm₀⟩ := normal_center hm
  let S := ContinuousLinearMap.fst ℝ (Space c) (Space r)
  let T := ContinuousLinearMap.snd ℝ (Space c) (Space r)
  have ha : Integrable (fun z => X z.1.1) J.law := (hi.comp_measurePreserving J.original).integrable (by norm_num)
  have hb : Integrable (fun z => U z.1.1) J.law := (hj.comp_measurePreserving J.original).integrable (by norm_num)
  have hc : (∫ z, X z.1.1 ∂J.law) = 0 :=
    (J.original.hasLaw.integral_comp hx.aestronglyMeasurable).trans hx₀
  have hd : (∫ z, U z.1.1 ∂J.law) = 0 :=
    (J.original.hasLaw.integral_comp hu.aestronglyMeasurable).trans hu₀
  have hn' := hn₁.integrable (by norm_num)
  have hm' := hm₁.integrable (by norm_num)
  constructor
  · have h₁ := S.integrable_comp ha
    have h₂ := (h₁.sub hn').prodMk (hb.sub hm')
    change (∫ z, arrange e A L g (S (X z.1.1) - z.2,U z.1.1 - z.1.2) ∂J.law) = 0
    erw [(arrange e A L g).integral_comp_comm h₂,
      integral_pair (h₁.sub hn') (hb.sub hm'),integral_sub h₁ hn',integral_sub hb hm',
      S.integral_comp_comm ha]
    rw [hc,hd,hn₀,hm₀,map_zero,sub_zero,sub_zero]
    exact map_zero (arrange e A L g)
  · change (∫ z, T (X z.1.1) ∂J.law) = 0
    erw [T.integral_comp_comm ha]
    rw [hc,map_zero]

variable (s : Setup p r)

def second (X : Ω → Space c × Space r) (U : Ω → Space h) (ω : Sample Ω h c) :=
  encode s (diff e A L g X U ω) (warm X ω)

omit [IsProbabilityMeasure μ] in
theorem second_meas (hx : Measurable X) (hu : Measurable U) :
    Measurable (second e A L g s X U) :=
  encode_meas s (diff_meas e A L g hx hu) (hx.snd.comp measurable_fst.fst)

theorem second_moments (hx : Measurable X) (hu : Measurable U) (hg : 0 ≤ g)
    (hi : MemLp X 2 μ) (hj : MemLp U 2 μ)
    (hx₀ : ∫ ω, X ω ∂μ = 0) (hu₀ : ∫ ω, U ω ∂μ = 0) :
    MemLp (second e A L g s X U) 2 J.law ∧ (∫ ω, second e A L g s X U ω ∂J.law) = 0 := by
  obtain ⟨hd,hw⟩ := joined_center e A L g J hx hu hi hj hx₀ hu₀
  have hy : MemLp (warm (h := h) X) 2 J.law :=
    (hi.comp_measurePreserving J.original).continuousLinearMap_comp
      (ContinuousLinearMap.snd ℝ (Space c) (Space r))
  have hz := diff_lp e A L g J hx hu hg
  exact ⟨encode_lp s (diff_meas e A L g hx hu) (hx.snd.comp measurable_fst.fst) hz hy,
    encode_center s hz hy hd hw⟩

end Six.MeanDegrade
