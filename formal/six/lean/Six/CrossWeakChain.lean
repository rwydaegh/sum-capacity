import Six.CrossWeakMove

/-! # Joining changes of the two receiver blocks -/

noncomputable section
namespace Six.CrossWeak

open MeasureTheory ProbabilityTheory Letters.Channel LowTransport
open scoped ENNReal

variable {l m : ℕ} {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {X Y Z : Ω → Space l}

private theorem triangle (hx : Measurable X) (hz : Measurable Z)
    (hi : Integrable (fun ω => ‖X ω - Y ω‖^2) μ)
    (hj : Integrable (fun ω => ‖Y ω - Z ω‖^2) μ) :
    Integrable (fun ω => ‖X ω - Z ω‖^2) μ ∧
    (∫ ω, ‖X ω - Z ω‖^2 ∂μ) ≤ 2 * ((∫ ω, ‖X ω - Y ω‖^2 ∂μ) +
      (∫ ω, ‖Y ω - Z ω‖^2 ∂μ)) := by
  have hh (ω : Ω) : ‖X ω - Z ω‖^2 ≤ 2 * (‖X ω - Y ω‖^2 + ‖Y ω - Z ω‖^2) := by
    have h : ‖X ω - Z ω‖ ≤ ‖X ω - Y ω‖ + ‖Y ω - Z ω‖ := by
      simpa only [sub_add_sub_cancel] using norm_add_le (X ω - Y ω) (Y ω - Z ω)
    nlinarith only [pow_le_pow_left₀ (norm_nonneg _) h 2,
      sq_nonneg (‖X ω - Y ω‖ - ‖Y ω - Z ω‖)]
  have he := (hi.fun_add hj).const_mul 2
  have ht : Integrable (fun ω => ‖X ω - Z ω‖^2) μ :=
    he.mono' ((hx.sub hz).norm.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun ω => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hh ω)
  refine ⟨ht,(integral_mono ht he hh).trans_eq ?_⟩
  rw [integral_const_mul, integral_add hi hj]

local notation "E" => Space l × Space m

variable {P Q R : Measure (Space l × Space m)} {K L : ℝ}

theorem Move.symm (h : Move P Q K) : Move Q P K := by
  cases h with
  | intro ν F G hf hg hi hj hc =>
    refine Move.intro ν G F hg hf ?_ ?_ ?_
    · simpa only [norm_sub_rev (G _).1] using hi
    · simpa only [norm_sub_rev (G _).2] using hj
    · simpa only [norm_sub_rev (G _).1, norm_sub_rev (G _).2] using hc

theorem Move.mono (h : Move P Q K) (he : K ≤ L) : Move P Q L := by
  cases h with
  | intro ν F G hf hg hi hj hc =>
    exact Move.intro ν F G hf hg hi hj (hc.trans he)

set_option maxHeartbeats 600000 in
theorem Move.trans (h : Move P Q K) (g : Move Q R L) : Move P R (2*(K+L)) := by
  cases h with
  | intro ν F G hf hg hi hj hc =>
    cases g with
    | intro ρ U V hu hv ha hb hd =>
      let π := ρ.map (fun ω => (U ω,V ω))
      have hp : MeasurePreserving (fun ω => (U ω,V ω)) ρ π :=
        ⟨hu.measurable.prodMk hv.measurable,rfl⟩
      have : IsProbabilityMeasure π :=
        (Measure.isProbabilityMeasure_map_iff hp.measurable.aemeasurable).mpr inferInstance
      have he : π.fst = ν.map G := by
        unfold π
        rw [Measure.fst_map_prodMk hu.measurable hv.measurable,hu.map_eq,hg.map_eq]
      let σ := ν ⊗ₘ π.condKernel.comap G hg.measurable
      have h₁ : MeasurePreserving Prod.fst σ ν := ⟨measurable_fst,Measure.fst_compProd _ _⟩
      have h₂ : MeasurePreserving (Prod.map G id) σ π := lift_plan hg.measurable π he
      have h₃ : MeasurePreserving Prod.snd π R := by
        refine ⟨measurable_snd,?_⟩
        unfold π
        rw [Measure.map_map measurable_snd hp.measurable]
        exact hv.map_eq
      have h₄ : MeasurePreserving Prod.snd σ R := h₃.comp h₂
      let D (z : (E) × E) := ‖z.1.1 - z.2.1‖^2
      let H (z : (E) × E) := ‖z.1.2 - z.2.2‖^2
      have hD : Measurable D := by unfold D; fun_prop
      have hH : Measurable H := by unfold H; fun_prop
      have hdi : Integrable D π := by
        unfold π
        rw [integrable_map_measure hD.aestronglyMeasurable hp.measurable.aemeasurable]
        exact ha
      have hhi : Integrable H π := by
        unfold π
        rw [integrable_map_measure hH.aestronglyMeasurable hp.measurable.aemeasurable]
        exact hb
      have hK := (congrArg₂ (· + ·) (h₁.hasLaw.integral_comp hi.aestronglyMeasurable)
        (h₁.hasLaw.integral_comp hj.aestronglyMeasurable)).trans_le hc
      have hL := (congrArg₂ (· + ·) ((h₂.hasLaw.integral_comp hdi.aestronglyMeasurable).trans
        (hp.hasLaw.integral_comp hdi.aestronglyMeasurable).symm)
        ((h₂.hasLaw.integral_comp hhi.aestronglyMeasurable).trans
        (hp.hasLaw.integral_comp hhi.aestronglyMeasurable).symm)).trans_le hd
      have hm := hf.comp h₁
      obtain ⟨hi',hi''⟩ := triangle hm.measurable.fst h₄.measurable.fst
        (h₁.integrable_comp_of_integrable hi) (h₂.integrable_comp_of_integrable hdi)
      obtain ⟨hj',hj''⟩ := triangle hm.measurable.snd h₄.measurable.snd
        (h₁.integrable_comp_of_integrable hj) (h₂.integrable_comp_of_integrable hhi)
      refine Move.intro σ _ _ hm h₄ hi' hj' ?_
      simp only [Function.comp_apply,Prod.map,id_eq,D,H] at hK hL hi'' hj'' ⊢
      linarith only [hK,hL,hi'',hj'']

end Six.CrossWeak
