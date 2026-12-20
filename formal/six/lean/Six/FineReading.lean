import Six.FineProfile
import Six.PathCoupling
import Six.EulerEndpoint
import Letters.LabelBalance

/-! The mutual information in a finite Gaussian mixture is the entropy
difference used to optimize a split. The joint measure is written with
the reading first and the label last. -/
noncomputable section

namespace Six.FineInformation

open MeasureTheory ProbabilityTheory InformationTheory Letters Letters.Channel
  Letters.Channel.GaussianInputs Letters.Entropy Letters.ShiftLaw Real Finset Six.Label
open scoped ENNReal ProbabilityTheory

variable {Ω α ι : Type} [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace ι]
  {n : ℕ} {t : ℝ}

private theorem swap_rule {β : Type} [MeasurableSpace β] (ν : Measure Ω) [IsProbabilityMeasure ν]
    {L : Ω → α} {U : Ω → β} (hl : Measurable L) (hm : Measurable U) (γ₀ : Measure α)
    [IsProbabilityMeasure γ₀] :
    klDiv (ν.map (fun z => (L z,U z))) (γ₀.prod (ν.map U)) =
      klDiv (ν.map (fun z => (U z,L z))) ((ν.map U).prod γ₀) := by
  have hk := Channel.kl_rearrange (ν.map (fun z => (L z,U z)))
    (γ₀.prod (ν.map U)) (MeasurableEquiv.prodComm : α × β ≃ᵐ β × α)
  change _ = klDiv ((ν.map (fun z => (L z,U z))).map Prod.swap)
    ((γ₀.prod (ν.map U)).map Prod.swap) at hk
  rw [Measure.prod_swap, Measure.map_map measurable_swap (hl.prodMk hm)] at hk
  exact hk

private theorem kl_normalized (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : Ω → Space n} {L : Ω → α} (hX : Measurable X) (hL : Measurable L) (ht : 0 < t) :
    let ν := μ.prod (stdGaussian (Space n))
    let U := fun z : Ω × Space n => (√t)⁻¹ • X z.1 + z.2
    ListIndex.info (added μ X L t) (μ.map L) =
      klDiv (ν.map (fun z => (L z.1,U z))) ((μ.map L).prod (ν.map U)) := by
  dsimp only
  let G := stdGaussian (Space n)
  let U := fun z : Ω × Space n => (√t)⁻¹ • X z.1 + z.2
  let V := fun z : Ω × Space n => X z.1 + z.2
  let ν := μ.prod G
  let e : Space n ≃ᵐ Space n :=
    ⟨⟨fun z => √t • z, fun z => (√t)⁻¹ • z,
      fun z => inv_smul_smul₀ (sqrt_pos.mpr ht).ne' z,
      fun z => smul_inv_smul₀ (sqrt_pos.mpr ht).ne' z⟩,
      measurable_id.const_smul (√t), measurable_id.const_smul (√t)⁻¹⟩
  let d : Space n × α ≃ᵐ Space n × α :=
    MeasurableEquiv.prodCongr e (MeasurableEquiv.refl _)
  let T := Prod.map (id : Ω → Ω) e
  have hm : Measurable U := ((hX.comp measurable_fst).const_smul (√t)⁻¹).add measurable_snd
  have hv : Measurable V := (hX.comp measurable_fst).add measurable_snd
  have hl : Measurable (fun z : Ω × Space n => L z.1) := hL.comp measurable_fst
  have he : ν.map T = μ.prod (normal n t) := by
    have h := Measure.map_prod_map μ G measurable_id e.measurable
    rw [Measure.map_id] at h
    exact h.symm
  have hx : e ∘ U = V ∘ T := by
    funext z
    change √t • ((√t)⁻¹ • X z.1 + z.2) = X z.1 + √t • z.2
    rw [smul_add, smul_inv_smul₀ (sqrt_pos.mpr ht).ne']
  have hu : (ν.map U).map e = (μ.prod (normal n t)).map V := by
    rw [Measure.map_map e.measurable hm, hx, ← he,
      Measure.map_map hv (measurable_id.prodMap e.measurable)]
  have hj : (ν.map (fun z => (U z,L z.1))).map d = added μ X L t := by
    rw [Measure.map_map d.measurable (hm.prodMk hl), added, ← he,
      Measure.map_map (hv.prodMk hl) (measurable_id.prodMap e.measurable)]
    exact congrArg (Measure.map · ν) (funext fun z => Prod.ext (congrFun hx z) rfl)
  have hr : ((ν.map U).prod (μ.map L)).map d =
      (added μ X L t).fst.prod (μ.map L) := by
    change ((ν.map U).prod (μ.map L)).map (Prod.map e id) = _
    rw [← Measure.map_prod_map _ _ e.measurable measurable_id, Measure.map_id, hu,
      added, Measure.fst, Measure.map_map measurable_fst (hv.prodMk hl)]
    rfl
  have hpν : IsProbabilityMeasure ν := by unfold ν G; infer_instance
  have hpl : IsProbabilityMeasure (μ.map L) :=
    (Measure.isProbabilityMeasure_map_iff hL.aemeasurable).mpr inferInstance
  have hk := swap_rule ν hl hm (μ.map L)
  have hk' := Channel.kl_rearrange (ν.map (fun z => (U z,L z.1))) ((ν.map U).prod (μ.map L)) d
  rw [hj, hr] at hk'
  have hjoint : ListIndex.info (added μ X L t) (μ.map L) =
      klDiv (ν.map (fun z => (L z.1,U z))) ((μ.map L).prod (ν.map U)) :=
    (hk.trans hk').symm
  exact hjoint

theorem added_info (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : Ω → Space n} {L : Ω → α} (hX : Measurable X) (hL : Measurable L) (ht : 0 < t)
    (hi : Integrable (fun ω => ‖(√t)⁻¹ • X ω‖^2) μ) :
    ListIndex.info (added μ X L t) (μ.map L) ≠ ∞ ∧
    (ListIndex.info (added μ X L t) (μ.map L)).toReal =
      Smoothed.entropy μ (fun ω => (√t)⁻¹ • X ω) -
        Smoothed.entropyGiven μ L (fun ω => (√t)⁻¹ • X ω) := by
  rw [kl_normalized μ hX hL ht]
  exact Smoothed.labelled_klDiv (μ := μ) (L := L) (X := fun ω => (√t)⁻¹ • X ω) hL
    (hX.const_smul (√t)⁻¹) hi

end Six.FineInformation
