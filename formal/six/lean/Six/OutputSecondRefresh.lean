import Six.OutputSecondLabel

/-! The retained readings of the direct sender can be generated with
fresh pilot noises. Their joint law with the direct signal is the
only quantity needed for the label disclosure. -/

noncomputable section
namespace Six.OutputSecond

open Letters.Channel GaussianInputs MeasureTheory ProbabilityTheory InformationTheory HeatShift Real
open scoped ENNReal

variable {Ω Ξ Φ U V : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    [MeasurableSpace Φ] [MeasurableSpace U] [MeasurableSpace V]
    (μ : Measure Ω) (ν : Measure Ξ) (ρ : Measure Φ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]
    {l m r : ℕ} {a θ : ℝ} {C : Ω → U} {O : Ω → Space r}
    {L : Ξ → Space l} {X : Ξ → Space m} {R : Ξ → Space r}
    {K : Φ → Space l × Space m} {B : Φ → Space r} {N : Φ → V}

def pilotData (L : Ξ → Space l) (X : Ξ → Space m) (R : Ξ → Space r) (θ : ℝ) :=
  (ν.prod (normal m θ)).map (fun z => ((L z.1,X z.1 + z.2),R z.1))

local notation "D" => (Space l × Space m) × Space r

theorem refresh (a q : ℝ)
    (hc : Measurable C) (ho : Measurable O) (hl : Measurable L) (hx : Measurable X)
    (hr : Measurable R)
    (h : MeasurePreserving (fun z => (K z,B z)) ρ (pilotData ν L X R θ)) :
    freshH (μ.prod ν) (L ∘ Prod.snd) (C ∘ Prod.fst) (X ∘ Prod.snd)
      (fun z => R z.2 + a • O z.1) θ q =
    sideH (ρ.prod μ) (fun z => (K z.1,C z.2)) (fun z => B z.1 + a • O z.2) q := by
  let e : (Space l × Space m) × U ≃ᵐ (Space l × U) × Space m :=
    ⟨⟨fun z => ((z.1.1,z.2),z.1.2), fun z => ((z.1.1,z.2),z.1.2),
      fun _ => rfl,fun _ => rfl⟩,(measurable_fst.fst.prodMk measurable_snd).prodMk measurable_fst.snd,
      (measurable_fst.fst.prodMk measurable_snd).prodMk measurable_fst.snd⟩
  let A := fun z : Ξ × Space m => ((L z.1,X z.1 + z.2),R z.1)
  have ha : Measurable A := ((hl.comp measurable_fst).prodMk
    ((hx.comp measurable_fst).add measurable_snd)).prodMk (hr.comp measurable_fst)
  let σ := (pilotData ν L X R θ).prod μ
  have hp : MeasurePreserving A (ν.prod (normal m θ)) (pilotData ν L X R θ) := ⟨ha,rfl⟩
  let f := fun z : D × Ω => (z.1.1,C z.2)
  let g := fun z : D × Ω => z.1.2 + a • O z.2
  have hf : Measurable f := measurable_fst.fst.prodMk (hc.comp measurable_snd)
  have hg : Measurable g := measurable_fst.snd.add ((ho.comp measurable_snd).const_smul a)
  let : IsProbabilityMeasure (pilotData ν L X R θ) :=
    (Measure.isProbabilityMeasure_map_iff ha.aemeasurable).mpr inferInstance
  let : IsProbabilityMeasure σ := by unfold σ; infer_instance
  have hs := sideH_reorder σ q hf hg e
  have ht := (hp.prod (MeasurePreserving.id μ)).comp
    (Measure.measurePreserving_swap.comp (measurePreserving_prodAssoc μ ν (normal m θ)))
  have ht' := h.prod (MeasurePreserving.id μ)
  rw [sideH_comp σ _ q hf hg ht',sideH_comp σ _ q (e.measurable.comp hf) hg ht] at hs
  exact hs.symm

set_option maxHeartbeats 74000 in
theorem refresh_label [StandardBorelSpace V] [Nonempty V] (a q : ℝ)
    (hc : Measurable C) (ho : Measurable O) (hl : Measurable L) (hx : Measurable X)
    (hr : Measurable R) (hk : Measurable K) (hb : Measurable B) (hn : Measurable N)
    (h : MeasurePreserving (fun z => (K z,B z)) ρ (pilotData ν L X R θ))
    (hi : conditionalInfo ρ K B N ≠ ∞) :
    freshH (μ.prod ν) (L ∘ Prod.snd) (C ∘ Prod.fst) (X ∘ Prod.snd)
      (fun z => R z.2 + a • O z.1) θ q ≤
    sideH (ρ.prod μ) (fun z => ((K z.1,C z.2),N z.1)) (fun z => B z.1 + a • O z.2) q +
      2 * (conditionalInfo ρ K B N).toReal := by
  rw [refresh μ ν ρ a q hc ho hl hx hr h]
  have hf : Measurable (fun z : Space r × Ω => z.1 + a • O z.2) :=
    measurable_fst.add ((ho.comp measurable_snd).const_smul a)
  have he := label_disclosure ρ μ q hk hn hb hc hf hi
  exact he

end Six.OutputSecond
