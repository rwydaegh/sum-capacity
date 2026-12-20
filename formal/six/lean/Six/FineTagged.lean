import Six.FineSamples

/-! Marginals of a coupling with a finite label. -/
noncomputable section

namespace Six.FineInformation

open MeasureTheory ProbabilityTheory InformationTheory Letters Letters.Channel
  Letters.Channel.GaussianInputs Letters.Entropy Letters.ShiftLaw Real Finset Six.Label
open scoped ENNReal ProbabilityTheory

variable {α Ω Z : Type} [MeasurableSpace α] [MeasurableSpace Ω] [MeasurableSpace Z]
  {n : ℕ} {t u : ℝ}

def extend (J : Measure (Space n × α)) (t : ℝ) :=
  (J.prod (normal n t)).map (fun z => (z.1.1 + z.2,z.1.2))

theorem extend_joint (μ : Measure Ω) [IsProbabilityMeasure μ] {X : Ω → Space n} {L : Ω → α}
    (hX : Measurable X) (hL : Measurable L) (t : ℝ) :
    extend (joint μ X L) t = added μ X L t := by
  have hm : Measurable (fun z : (Space n × α) × Space n => (z.1.1 + z.2,z.1.2)) := by fun_prop
  have h := Measure.map_prod_map μ (normal n t) (hX.prodMk hL) measurable_id
  rw [Measure.map_id] at h
  rw [extend, joint, h, Measure.map_map hm ((hX.prodMk hL).prodMap measurable_id)]
  rfl

theorem extend_added (μ : Measure Ω) [IsProbabilityMeasure μ] {X : Ω → Space n} {L : Ω → α}
    (hX : Measurable X) (hL : Measurable L) (ht : 0 ≤ t) (hu : 0 ≤ u) :
    extend (added μ X L t) u = added μ X L (t+u) := by
  have hg : MeasurePreserving (fun z : Space n × Space n => z.1 + z.2)
      ((normal n t).prod (normal n u)) (normal n (t+u)) := by
    have he : GaussianInputs.mix (n := n) 1 = fun z => z.1 + z.2 := by funext z; simp [GaussianInputs.mix]
    simpa only [he, one_pow, one_mul] using (mix_law (n := n) 1 ht hu)
  have hp := ((MeasurePreserving.id μ).prod hg).comp
    (measurePreserving_prodAssoc μ (normal n t) (normal n u))
  have hm : Measurable (fun z : Ω × Space n => (X z.1 + z.2,L z.1)) := by fun_prop
  have hk : Measurable (fun z : (Space n × α) × Space n => (z.1.1 + z.2,z.1.2)) := by fun_prop
  have h := Measure.map_prod_map (μ.prod (normal n t)) (normal n u) hm measurable_id
  rw [Measure.map_id] at h
  rw [extend, added, added, h, Measure.map_map hk (hm.prodMap measurable_id),
    ← hp.map_eq, Measure.map_map hm hp.measurable]
  congr 1
  funext z
  exact Prod.ext (add_assoc _ _ _) rfl

variable [Fintype α] [MeasurableSingletonClass α]

theorem joint_conditional (w : Law α) (K : α → Measure Ω) [∀ a, IsProbabilityMeasure (K a)]
    {X : α × Ω → Space n} (hX : Measurable X) :
    joint (w.dist ⊗ₘ family K) X Prod.fst =
      (w.dist ⊗ₘ family (fun a => (K a).map (fun z => X (a,z)))).map Prod.swap := by
  ext s hs
  rw [joint, Measure.map_apply (hX.prodMk measurable_fst) hs,
    Measure.compProd_apply (hs.preimage (hX.prodMk measurable_fst)),
    Measure.map_apply measurable_swap hs, Measure.compProd_apply (hs.preimage measurable_swap)]
  refine lintegral_congr fun a => ?_
  exact (Measure.map_apply (μ := K a) (hX.comp measurable_prodMk_left)
    ((hs.preimage measurable_swap).preimage measurable_prodMk_left)).symm

theorem added_conditional (w : Law α) (K : α → Measure Ω) [∀ a, IsProbabilityMeasure (K a)]
    {X : α × Ω → Space n} (hX : Measurable X) (t : ℝ) :
    added (w.dist ⊗ₘ family K) X Prod.fst t =
      (w.dist ⊗ₘ family (fun a =>
        ((K a).prod (normal n t)).map (fun z => X (a,z.1) + z.2))).map Prod.swap := by
  refine Measure.ext_of_lintegral _ fun φ hφ => ?_
  have h : Measurable (fun z : (α × Ω) × Space n => (X z.1 + z.2,z.1.1)) := by fun_prop
  erw [added, lintegral_map hφ h, lintegral_prod _ (hφ.comp h).aemeasurable,
    Measure.lintegral_compProd (hφ.comp h).lintegral_prod_right',
    lintegral_map hφ measurable_swap, Measure.lintegral_compProd (hφ.comp measurable_swap)]
  refine lintegral_congr fun a => ?_
  have hm : Measurable (fun z : Ω × Space n => X (a,z.1) + z.2) :=
    ((hX.comp measurable_prodMk_left).comp measurable_fst).add measurable_snd
  have hv : Measurable (fun y : Space n => φ (y,a)) := hφ.comp measurable_prodMk_right
  change _ = ∫⁻ y, φ (y,a) ∂((K a).prod (normal n t)).map (fun z => X (a,z.1) + z.2)
  erw [lintegral_map hv hm, lintegral_prod _ (hv.comp hm).aemeasurable]
  rfl

end Six.FineInformation
