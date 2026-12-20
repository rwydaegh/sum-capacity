import Six.Basic
import Mathlib.InformationTheory.KullbackLeibler.ChainRule
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.Probability.Kernel.Disintegration.Integral
import Mathlib.Probability.Kernel.Composition.RadonNikodym

/-!
# Tensorization of quadratic transport inequalities

The coupling is itself a probability kernel. This permits an arbitrary
measurable parameter in the first marginal. To couple two coordinates,
draw the first pair and then use the original first coordinate as an
additional parameter for the conditional coupling of the second pair.
-/

noncomputable section
namespace Six.Transport

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal ProbabilityTheory

variable {E F : Type} [MeasurableSpace E] [MeasurableSpace F]

/-- Every input kernel admits a coupling with the same reference law in
every fiber. Both the cost and the divergence allow the value infinity. -/
def Bound (γ : Measure E) (c : E × E → ℝ≥0∞) : Prop :=
  ∀ ⦃U : Type⦄ [MeasurableSpace U] (θ : Kernel U E) [IsMarkovKernel θ],
    ∃ κ : Kernel U (E × E), IsMarkovKernel κ ∧ (∀ u, (κ u).map Prod.fst = θ u) ∧
      (∀ u, (κ u).map Prod.snd = γ) ∧
      ∀ u, (∫⁻ p, c p ∂κ u) ≤ 2 * klDiv (θ u) γ

variable {γ : Measure E} {c : E × E → ℝ≥0∞} {d : F × F → ℝ≥0∞}

/-- Change both coordinates and the reference law by a measurable
equivalence, measuring the cost in the original coordinates. -/
theorem Bound.map [IsProbabilityMeasure γ] (h : Bound γ c) (e : E ≃ᵐ F)
    (hd : Measurable d) (he : ∀ x y, d (e x, e y) = c (x,y)) : Bound (γ.map e) d := by
  intro U _ θ _
  let T := θ.map e.symm
  let : IsMarkovKernel T := Kernel.IsMarkovKernel.map θ e.symm.measurable
  obtain ⟨κ, hκ, h₁, h₂, hc⟩ := h T
  have hm := e.measurable.prodMap e.measurable
  refine ⟨κ.map (Prod.map e e), Kernel.IsMarkovKernel.map κ hm, ?_, ?_, ?_⟩
  · intro u
    rw [Kernel.map_apply _ hm, Measure.map_map measurable_fst hm,
      show Prod.fst ∘ Prod.map e e = e ∘ Prod.fst by rfl,
      ← Measure.map_map e.measurable measurable_fst, h₁, show T u = (θ u).map e.symm from Kernel.map_apply θ e.symm.measurable u,
      Measure.map_map e.measurable e.symm.measurable, e.self_comp_symm, Measure.map_id]
  · intro u
    rw [Kernel.map_apply _ hm, Measure.map_map measurable_snd hm,
      show Prod.snd ∘ Prod.map e e = e ∘ Prod.snd by rfl,
      ← Measure.map_map e.measurable measurable_snd, h₂]
  · intro u
    let : IsProbabilityMeasure (γ.map e) :=
      (Measure.isProbabilityMeasure_map_iff e.measurable.aemeasurable).mpr inferInstance
    have hu := klDiv_map_le (θ u) (γ.map e) e.symm.measurable
    rw [Measure.map_map e.symm.measurable e.measurable, e.symm_comp_self, Measure.map_id] at hu
    rw [Kernel.map_apply _ hm, lintegral_map hd hm]
    simp only [Prod.map, he]
    refine (hc u).trans (mul_le_mul_right ?_ _)
    rw [show T u = (θ u).map e.symm from Kernel.map_apply θ e.symm.measurable u]
    exact hu

section ChainRule

variable [StandardBorelSpace F]

/-- The expected conditional divergence is bounded by the divergence of
the two joint experiments with the same first marginal. No absolute
continuity assumption is needed on fibers of zero measure. -/
theorem conditional_kl_le (μ : Measure E) [IsProbabilityMeasure μ] (K R : Kernel E F)
    [IsMarkovKernel K] [IsMarkovKernel R] :
    (∫⁻ x, klDiv (K x) (R x) ∂μ) ≤ klDiv (μ ⊗ₘ K) (μ ⊗ₘ R) := by
  by_cases ha : μ ⊗ₘ K ≪ μ ⊗ₘ R
  · rw [klDiv_eq_lintegral_klFun_of_ac ha, Measure.lintegral_compProd (by fun_prop)]
    refine le_of_eq (lintegral_congr_ae ?_)
    filter_upwards [ha.kernel_of_compProd,
      Measure.ae_ae_of_ae_compProd (rnDeriv_measure_compProd_right μ K R)] with x hx hx'
    rw [klDiv_eq_lintegral_klFun_of_ac hx]
    refine lintegral_congr_ae ?_
    filter_upwards [hx', Kernel.rnDeriv_eq_rnDeriv_measure (κ := K) (η := R) (a := x)]
      with y hy hy'
    rw [hy, hy']
  · rw [klDiv_of_not_ac ha]
    exact le_top

variable [StandardBorelSpace E] [Nonempty F]
    {U : Type} [MeasurableSpace U] {δ : Measure F}

private theorem kl_split [IsProbabilityMeasure γ] [IsProbabilityMeasure δ]
    (θ : Kernel U (E × F)) [IsMarkovKernel θ] (u : U) :
    klDiv (θ.fst u) γ + (∫⁻ x, klDiv (θ.condKernel (u,x)) δ ∂θ.fst u) ≤
      klDiv (θ u) (γ.prod δ) := by
  let K := θ.condKernel.comap (Prod.mk u) measurable_prodMk_left
  have he : θ u = θ.fst u ⊗ₘ K := by
    ext s hs
    rw [Measure.compProd_apply hs]
    exact (lintegral_condKernel_mem (κ := θ) u hs).symm
  rw [he, ← Measure.compProd_const, klDiv_compProd_eq_add]
  exact add_le_add le_rfl (conditional_kl_le (θ.fst u) K (Kernel.const E δ))

end ChainRule

section Join

variable {U : Type} [MeasurableSpace U]

private def group (p : (E × E) × (F × F)) : (E × F) × (E × F) :=
  ((p.1.1,p.2.1),(p.1.2,p.2.2))

private theorem measurable_group : Measurable (group (E := E) (F := F)) := by
  unfold group
  fun_prop

variable (A : Kernel U (E × E)) (B : Kernel (U × E) (F × F))
    [IsMarkovKernel A] [IsMarkovKernel B]

private def coupled : Kernel U ((E × F) × (E × F)) :=
  (A ⊗ₖ B.comap (fun q : U × E × E => (q.1,q.2.1))
    (measurable_fst.prodMk measurable_snd.fst)).map group

private instance markov_coupled : IsMarkovKernel (coupled A B) :=
  Kernel.IsMarkovKernel.map _ measurable_group

private theorem lintegral_coupled (u : U) {f : (E × F) × (E × F) → ℝ≥0∞}
    (hf : Measurable f) :
    (∫⁻ p, f p ∂coupled A B u) =
      ∫⁻ x, ∫⁻ y, f ((x.1,y.1),(x.2,y.2)) ∂B (u,x.1) ∂A u := by
  rw [coupled, Kernel.map_apply _ measurable_group, lintegral_map hf measurable_group,
    Kernel.lintegral_compProd _ _ _ (by exact hf.comp measurable_group)]
  rfl

private theorem use_marginal {μ : Measure E} {ν : Measure F} {p : E → F} (hp : Measurable p)
    (he : μ.map p = ν) {f : F → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ z, f (p z) ∂μ) = ∫⁻ y, f y ∂ν := by
  rw [← he, lintegral_map hf hp]

private theorem coupled_snd {δ : Measure F} [IsProbabilityMeasure γ] [IsProbabilityMeasure δ]
    (ha : ∀ u, (A u).map Prod.snd = γ) (hb : ∀ q, (B q).map Prod.snd = δ) (u : U) :
    (coupled A B u).map Prod.snd = γ.prod δ := by
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [lintegral_map hf measurable_snd]
  have hi : Measurable (fun z : (E × F) × (E × F) => f z.2) := hf.comp measurable_snd
  rw [lintegral_coupled A B u hi, lintegral_prod _ hf.aemeasurable]
  have he (x : E × E) :
      (∫⁻ y, f (x.2, y.2) ∂B (u,x.1)) = ∫⁻ y, f (x.2, y) ∂δ :=
    use_marginal measurable_snd (hb (u,x.1)) (hf.comp measurable_prodMk_left)
  simp_rw [he]
  exact use_marginal measurable_snd (ha u) hf.lintegral_prod_right'

private theorem coupled_fst [StandardBorelSpace E] [StandardBorelSpace F] [Nonempty F]
    (θ : Kernel U (E × F)) [IsMarkovKernel θ]
    (ha : ∀ u, (A u).map Prod.fst = θ.fst u)
    (hb : ∀ q, (B q).map Prod.fst = θ.condKernel q) (u : U) :
    (coupled A B u).map Prod.fst = θ u := by
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [lintegral_map hf measurable_fst]
  have hi : Measurable (fun z : (E × F) × (E × F) => f z.1) := hf.comp measurable_fst
  rw [lintegral_coupled A B u hi, ← lintegral_condKernel hf u]
  have he (x : E × E) :
      (∫⁻ y, f (x.1, y.1) ∂B (u,x.1)) = ∫⁻ y, f (x.1, y) ∂θ.condKernel (u,x.1) :=
    use_marginal measurable_fst (hb (u,x.1)) (hf.comp measurable_prodMk_left)
  simp_rw [he]
  exact use_marginal measurable_fst (ha u) hf.lintegral_kernel_prod_right''

private theorem coupled_cost (hc : Measurable c) (hd : Measurable d) (u : U) :
    (∫⁻ p, c (p.1.1,p.2.1) + d (p.1.2,p.2.2) ∂coupled A B u) =
      (∫⁻ x, c x ∂A u) + ∫⁻ x, ∫⁻ y, d y ∂B (u,x.1) ∂A u := by
  have hm : Measurable (fun p : (E × F) × (E × F) => c (p.1.1,p.2.1) + d (p.1.2,p.2.2)) :=
    (hc.comp (measurable_fst.fst.prodMk measurable_snd.fst)).add
      (hd.comp (measurable_fst.snd.prodMk measurable_snd.snd))
  rw [lintegral_coupled A B u hm, ← lintegral_add_left hc]
  apply lintegral_congr
  intro x
  change (∫⁻ y, c x + d y ∂B (u,x.1)) = _
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]

end Join

/-- Tensorization from separate conditional couplings. The two coordinates
of the input kernel may be dependent. -/
theorem Bound.prod [StandardBorelSpace E] [StandardBorelSpace F] [Nonempty F]
    {δ : Measure F} [IsProbabilityMeasure γ] [IsProbabilityMeasure δ]
    (h : Bound γ c) (h' : Bound δ d) (hc : Measurable c) (hd : Measurable d) :
    Bound (γ.prod δ) (fun p => c (p.1.1,p.2.1) + d (p.1.2,p.2.2)) := by
  intro U _ θ _
  obtain ⟨A, hA, ha, ha', hac⟩ := h θ.fst
  obtain ⟨B, hB, hb, hb', hbc⟩ := h' θ.condKernel
  refine ⟨coupled A B, inferInstance, coupled_fst A B θ ha hb, coupled_snd A B ha' hb', ?_⟩
  intro u
  have hm : Measurable (fun x => ∫⁻ y, d y ∂B (u,x)) :=
    (hd.lintegral_kernel (κ := B)).comp measurable_prodMk_left
  rw [coupled_cost A B hc hd, use_marginal measurable_fst (ha u) hm]
  refine le_trans ?_ (mul_le_mul_right (kl_split (γ := γ) (δ := δ) θ u) 2)
  rw [mul_add, ← lintegral_const_mul' 2 _ (by norm_num)]
  exact add_le_add (hac u) (lintegral_mono fun x => hbc (u,x))

/-- Finite products of the scalar reference law, with squared Euclidean
cost on the coordinate vectors. The empty product has zero cost. -/
theorem Bound.pi (n : ℕ) {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    (h : Bound ρ (fun p => ENNReal.ofReal ((p.1 - p.2) ^ 2))) :
    Bound (Measure.pi (fun _ : Fin n => ρ))
      (fun p => ENNReal.ofReal (∑ i, (p.1 i - p.2 i) ^ 2)) := by
  induction n with
  | zero =>
    intro U _ θ _
    let δ := Measure.pi (fun _ : Fin 0 => ρ)
    refine ⟨θ ×ₖ Kernel.const U δ, inferInstance, ?_, ?_, ?_⟩
    · intro u
      rw [Kernel.prod_apply, Kernel.const_apply, Measure.map_fst_prod, measure_univ, one_smul]
    · intro u
      rw [Kernel.prod_apply, Kernel.const_apply, Measure.map_snd_prod, measure_univ, one_smul]
    · intro u
      simp
  | succ n ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0
    have hm := (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => ρ) 0).symm e
    rw [← hm.map_eq]
    refine Bound.map (h.prod ih (by fun_prop) (by fun_prop)) e.symm ?_ ?_
    · fun_prop
    intro x y
    obtain ⟨a, rfl⟩ := e.surjective x
    obtain ⟨b, rfl⟩ := e.surjective y
    rw [e.symm_apply_apply, e.symm_apply_apply, Fin.sum_univ_succ,
      ENNReal.ofReal_add (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    simp [e, Fin.tail]

end Six.Transport
