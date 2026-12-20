import Six.CrossWeakPlans

/-! # Coupling the last high observation independently of the weak Gaussian -/

noncomputable section
namespace Six.CrossWeak

open MeasureTheory ProbabilityTheory Letters.Channel GaussianInputs WeakTransport LowTransport
open scoped ENNReal

variable {l m : ℕ} {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {W Y : Ω → Space m} {Z N : Ω → Space l} {q r H : ℝ}

omit [IsProbabilityMeasure μ] in
private theorem combine (hw : Measurable W) {A : Ω → Space m}
    (hi : Integrable (fun ω => ‖W ω - A ω‖^2) μ)
    (hj : Integrable (fun ω => ‖A ω - Y ω‖^2) μ) (hy : Measurable Y) :
    Integrable (fun ω => ‖W ω - Y ω‖^2) μ ∧
    (∫ ω, ‖W ω - Y ω‖^2 ∂μ) ≤ 2*((∫ ω, ‖W ω - A ω‖^2 ∂μ) +
      (∫ ω, ‖A ω - Y ω‖^2 ∂μ)) := by
  have he (ω : Ω) : ‖W ω - Y ω‖^2 ≤ 2*(‖W ω - A ω‖^2 + ‖A ω - Y ω‖^2) := by
    have hh := norm_add_le (W ω - A ω) (A ω - Y ω)
    rw [sub_add_sub_cancel] at hh
    nlinarith only [pow_le_pow_left₀ (norm_nonneg _) hh 2,
      sq_nonneg (‖W ω - A ω‖ - ‖A ω - Y ω‖)]
  have ht := (hi.fun_add hj).const_mul 2
  have hf : Integrable (fun ω => ‖W ω - Y ω‖^2) μ := by
    refine ht.mono' ((hw.sub hy).norm.pow_const 2).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact he ω
  refine ⟨hf, (integral_mono hf ht he).trans_eq ?_⟩
  rw [integral_const_mul, integral_add hi hj]

set_option maxHeartbeats 550000 in
theorem attach_high (hz : Measurable Z) (hw : Measurable W) (hy : Measurable Y)
    (hn : MeasurePreserving (fun ω => (Y ω,N ω)) μ ((μ.map Y).prod (normal l q)))
    (hi : Integrable (fun ω => ‖Z ω - N ω‖^2) μ)
    (hj : Integrable (fun ω => ‖W ω - Y ω‖^2) μ)
    (hp : Partner (μ.map Y) r H) :
    PairPlan (μ.map (fun ω => (Z ω,W ω))) ((normal l q).prod (normal m r))
      (∫ ω, ‖Z ω - N ω‖^2 ∂μ) (2 * ((∫ ω, ‖W ω - Y ω‖^2 ∂μ) + H)) := by
  obtain ⟨π,hπ,hf,hs,hh,hc⟩ := hp
  let ρ := μ ⊗ₘ π.condKernel.comap Y hy
  have h₁ : MeasurePreserving Prod.fst ρ μ := ⟨measurable_fst, Measure.fst_compProd _ _⟩
  have h₂ : MeasurePreserving (Prod.map Y id) ρ π := lift_plan hy π hf
  have h₃ := lift_independent hy hn π.condKernel
  rw [h₂.map_eq] at h₃
  have h₄ : MeasurePreserving Prod.snd π (normal m r) := ⟨measurable_snd,hs⟩
  have h₅ : MeasurePreserving (fun z => (N z.1,z.2)) ρ ((normal l q).prod (normal m r)) :=
    Measure.measurePreserving_swap.comp ((h₄.prod (MeasurePreserving.id _)).comp h₃)
  have h₆ : MeasurePreserving (fun z => (Z z.1,W z.1)) ρ (μ.map (fun ω => (Z ω,W ω))) :=
    ((hz.prodMk hw).measurePreserving μ).comp h₁
  obtain ⟨hg,he⟩ := combine h₆.measurable.snd
    (h₁.integrable_comp_of_integrable hj) (h₂.integrable_comp_of_integrable hh) h₅.measurable.snd
  refine PairPlan.intro ρ _ _ h₆ h₅ (h₁.integrable_comp_of_integrable hi) hg
    (h₁.hasLaw.integral_comp hi.aestronglyMeasurable).le ?_
  exact he.trans (mul_le_mul_of_nonneg_left (add_le_add
    (h₁.hasLaw.integral_comp hj.aestronglyMeasurable).le
    ((h₂.hasLaw.integral_comp hh.aestronglyMeasurable).trans_le hc)) (by norm_num))

end Six.CrossWeak
