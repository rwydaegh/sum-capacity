import Six.VectorTransport

/-!
# Sampling a transport partner for a given observation

The original experiment stays intact. A kernel samples the new coordinate
using the observed vector and the auxiliary. The second marginal is the
reference law independently of the auxiliary.
-/

noncomputable section
namespace Six.Transport

open MeasureTheory ProbabilityTheory InformationTheory

open scoped ENNReal ProbabilityTheory

variable {E Ω U : Type} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
    [MeasurableSpace Ω] [MeasurableSpace U] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {L : Ω → U} {Y : Ω → E}

/-- Appending the last coordinate from the conditional coupling reproduces
the prescribed joint distribution while preserving the original sample. -/
private theorem partner_integral (hL : Measurable L) (hY : Measurable Y)
    (κ : Kernel U (E × E)) [IsMarkovKernel κ]
    (hκ : ∀ u, (κ u).map Prod.fst = condDistrib Y L μ u)
    {f : U × E × E → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ w, f (L w.1,Y w.1,w.2)
      ∂μ ⊗ₘ κ.condKernel.comap (fun x => (L x,Y x)) (hL.prodMk hY)) =
    ∫⁻ u, ∫⁻ p, f (u,p) ∂κ u ∂μ.map L := by
  let g := fun t : U × E => ∫⁻ z, f (t.1,t.2,z) ∂κ.condKernel t
  have hg : Measurable g :=
    (show Measurable (fun t : (U × E) × E => f (t.1.1,t.1.2,t.2)) from
      hf.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))).lintegral_kernel_prod_right'
  have hm : Measurable (fun w : Ω × E => f (L w.1,Y w.1,w.2)) :=
    hf.comp ((hL.comp measurable_fst).prodMk ((hY.comp measurable_fst).prodMk measurable_snd))
  rw [Measure.lintegral_compProd hm]
  change (∫⁻ x, g (L x,Y x) ∂μ) = _
  rw [← lintegral_map hg (hL.prodMk hY), ← compProd_map_condDistrib hL.aemeasurable hY.aemeasurable,
    Measure.lintegral_compProd hg]
  apply lintegral_congr
  intro u
  rw [← hκ u, ← Kernel.fst_apply]
  exact lintegral_condKernel (κ := κ) (hf.comp measurable_prodMk_left) u

/-- A coupling on an extension of the specified probability space. Its
first marginal is the original experiment. The auxiliary and the sampled
partner have product law. The cost uses the mean
of the relative entropies of the conditional laws. -/
theorem Bound.partner_conditional {γ : Measure E} [IsProbabilityMeasure γ] {c : E × E → ℝ≥0∞}
    (h : Bound γ c) (hc : Measurable c) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hL : Measurable L) (hY : Measurable Y) :
    ∃ P : Kernel Ω E, IsMarkovKernel P ∧
      (μ ⊗ₘ P).map (fun w => (L w.1,w.2)) = (μ.map L).prod γ ∧
      (∫⁻ w, c (Y w.1,w.2) ∂μ ⊗ₘ P) ≤
        2 * ∫⁻ u, klDiv (condDistrib Y L μ u) γ ∂μ.map L := by
  let : IsProbabilityMeasure (μ.map L) :=
    (Measure.isProbabilityMeasure_map_iff hL.aemeasurable).mpr inferInstance
  obtain ⟨κ, hκ, h₁, h₂, hk⟩ := h (condDistrib Y L μ)
  let P := κ.condKernel.comap (fun x => (L x,Y x)) (hL.prodMk hY)
  refine ⟨P, inferInstance, ?_, ?_⟩
  · refine Measure.ext_of_lintegral _ fun f hf => ?_
    have hm : Measurable (fun w : Ω × E => (L w.1,w.2)) :=
      (hL.comp measurable_fst).prodMk measurable_snd
    rw [lintegral_map hf hm, lintegral_prod _ hf.aemeasurable]
    refine (partner_integral hL hY κ h₁ (f := fun z => f (z.1,z.2.2))
      (hf.comp (measurable_fst.prodMk measurable_snd.snd))).trans ?_
    apply lintegral_congr
    intro u
    rw [← h₂ u]
    exact (lintegral_map (show Measurable (fun y => f (u,y)) from
      hf.comp measurable_prodMk_left) measurable_snd).symm
  · refine (partner_integral hL hY κ h₁ (hc.comp measurable_snd)).trans_le ?_
    rw [← lintegral_const_mul' 2 _ (by norm_num)]
    exact lintegral_mono fun u => hk u

/-- A coupling on an extension of the specified probability space. Its
first marginal is the original experiment. The auxiliary and the sampled
partner have product law. The relative entropy is taken on the joint law. -/
theorem Bound.partner {γ : Measure E} [IsProbabilityMeasure γ] {c : E × E → ℝ≥0∞}
    (h : Bound γ c) (hc : Measurable c) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hL : Measurable L) (hY : Measurable Y) :
    ∃ P : Kernel Ω E, IsMarkovKernel P ∧
      (μ ⊗ₘ P).map (fun w => (L w.1,w.2)) = (μ.map L).prod γ ∧
      (∫⁻ w, c (Y w.1,w.2) ∂μ ⊗ₘ P) ≤
        2 * klDiv (μ.map (fun x => (L x,Y x))) ((μ.map L).prod γ) := by
  let : IsProbabilityMeasure (μ.map L) :=
    (Measure.isProbabilityMeasure_map_iff hL.aemeasurable).mpr inferInstance
  obtain ⟨P,hP,hjoint,hcost⟩ := h.partner_conditional hc μ hL hY
  have hu := conditional_kl_le (μ.map L) (condDistrib Y L μ) (Kernel.const U γ)
  rw [compProd_map_condDistrib hL.aemeasurable hY.aemeasurable,
    Measure.compProd_const] at hu
  exact ⟨P,hP,hjoint,hcost.trans (mul_le_mul_right hu 2)⟩

open Letters.Channel

/-- Gaussian transport given an auxiliary on the original experiment.
The covariance factor A need not be diagonal. The cost is measured after
applying its inverse to the difference of the two vectors. -/
theorem gaussian_partner {n : ℕ} (μ : Measure Ω) [IsProbabilityMeasure μ]
    {Y : Ω → Space n} (hL : Measurable L) (hY : Measurable Y)
    (A : Space n ≃L[ℝ] Space n) :
    let γ := (stdGaussian (Space n)).map A
    ∃ P : Kernel Ω (Space n), IsMarkovKernel P ∧
      (μ ⊗ₘ P).map (fun w => (L w.1,w.2)) = (μ.map L).prod γ ∧
      (∫⁻ w, ENNReal.ofReal (‖A.symm (Y w.1 - w.2)‖ ^ 2) ∂μ ⊗ₘ P) ≤
        2 * ∫⁻ u, klDiv (condDistrib Y L μ u) γ ∂μ.map L := by
  let : IsProbabilityMeasure ((stdGaussian (Space n)).map A) :=
    (Measure.isProbabilityMeasure_map_iff A.continuous.aemeasurable).mpr inferInstance
  exact Bound.partner_conditional (VectorTransport.covariance A) (by fun_prop) μ hL hY

end Six.Transport
