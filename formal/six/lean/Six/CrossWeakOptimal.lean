import Six.CrossWeakAttach

/-! # The fresh high noise preserves the independent weak Gaussian -/

noncomputable section
namespace Six.CrossWeak

open MeasureTheory ProbabilityTheory Letters.Channel GaussianInputs WeakTransport LowTransport
open scoped ENNReal

variable {l m : ℕ} {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Z N : Ω → Space l} {W Y : Ω → Space m}
    {q r H : ℝ} (t : ℝ)

def heatLaw (P : Measure (Space m)) :=
  (P.prod (normal m t)).map (fun z => z.1 + z.2)

omit [IsProbabilityMeasure μ] in
theorem heatLaw_map (hy : Measurable Y) :
    heatLaw t (μ.map Y) = (μ.prod (normal m t)).map (heated Y) := by
  have hp := Measure.map_prod_map μ (normal m t) hy measurable_id
  rw [Measure.map_id] at hp
  unfold heatLaw
  rw [hp,Measure.map_map (by fun_prop) (hy.prodMap measurable_id)]
  rfl

theorem heat_independent (hy : Measurable Y)
    (hn : MeasurePreserving (fun ω => (Y ω,N ω)) μ ((μ.map Y).prod (normal l q))) :
    MeasurePreserving (fun z => (heated Y z,N z.1)) (μ.prod (normal m t))
      (((μ.prod (normal m t)).map (heated Y)).prod (normal l q)) := by
  let L := normal l q
  let R := normal m t
  let P := μ.map Y
  have hP : IsProbabilityMeasure P :=
    (Measure.isProbabilityMeasure_map_iff hy.aemeasurable).mpr inferInstance
  have hs := ((measurePreserving_prodAssoc P R L).symm MeasurableEquiv.prodAssoc).comp
    (((MeasurePreserving.id P).prod Measure.measurePreserving_swap).comp
      ((measurePreserving_prodAssoc P L R).comp (hn.prod (MeasurePreserving.id R))))
  have he : Measurable (fun z : Space m × Space m => z.1 + z.2) := measurable_fst.add measurable_snd
  rw [← heatLaw_map t hy]
  exact ((he.measurePreserving (P.prod R)).prod (MeasurePreserving.id L)).comp hs

theorem heat_plan (hz : Measurable Z) (hw : Measurable W) (hy : Measurable Y)
    (hn : MeasurePreserving (fun ω => (Y ω,N ω)) μ ((μ.map Y).prod (normal l q)))
    (hi : Integrable (fun ω => ‖Z ω - N ω‖^2) μ)
    (hj : Integrable (fun ω => ‖W ω - Y ω‖^2) μ)
    (hp : Partner (heatLaw t (μ.map Y)) r H) :
    PairPlan (observation μ Z W t) ((normal l q).prod (normal m r))
      (∫ ω, ‖Z ω - N ω‖^2 ∂μ) (2 * ((∫ ω, ‖W ω - Y ω‖^2 ∂μ) + H)) := by
  rw [heatLaw_map t hy] at hp
  have hh : (fun z : Ω × Space m => ‖heated W z - heated Y z‖^2) =
      fun z => ‖W z.1 - Y z.1‖^2 := by simp only [heated,add_sub_add_right_eq_sub]
  have hhi : Integrable (fun z => ‖heated W z - heated Y z‖^2) (μ.prod (normal m t)) := by
    rw [hh]
    exact hj.comp_fst _
  have hx : MeasurePreserving Prod.fst (μ.prod (normal m t)) μ := measurePreserving_fst
  have he := attach_high (hz.comp measurable_fst) (heated_measurable hw) (heated_measurable hy)
    (heat_independent t hy hn) (hi.comp_fst _) hhi hp
  rw [hh] at he
  erw [hx.hasLaw.integral_comp hi.aestronglyMeasurable,
    hx.hasLaw.integral_comp hj.aestronglyMeasurable] at he
  exact he

end Six.CrossWeak

/-! # Retaining the minimum while replacing the heated high block -/

namespace Six.CrossWeak

open MeasureTheory ProbabilityTheory Letters.Channel GaussianInputs WeakTransport LowTransport WeakNoise
open scoped ENNReal

variable {l m : ℕ} {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Z : Ω → Space l} {W Y : Ω → Space m}
    {q r H : ℝ} (t : ℝ)

omit [IsProbabilityMeasure μ] in
theorem observation_map {Ξ : Type} [MeasurableSpace Ξ] {ν : Measure Ξ}
    [IsProbabilityMeasure ν] {f : Ξ → Ω} (hf : MeasurePreserving f ν μ)
    (hz : Measurable Z) (hw : Measurable W) :
    observation ν (Z ∘ f) (W ∘ f) t = observation μ Z W t := by
  have hp := hf.prod (MeasurePreserving.id (normal m t))
  have hm : Measurable (fun z : Ω × Space m => (Z z.1,heated W z)) :=
    (hz.comp measurable_fst).prodMk (heated_measurable hw)
  unfold WeakTransport.observation
  rw [← hp.map_eq]
  exact (Measure.map_map hm hp.measurable).symm

theorem observation_law (hz : Measurable Z) (hw : Measurable W) :
    observation μ Z W t = observation (μ.map (fun ω => (Z ω,W ω))) Prod.fst Prod.snd t := by
  have h := hz.prodMk hw
  exact observation_map t (h.measurePreserving μ) measurable_fst measurable_snd

set_option maxHeartbeats 450000 in
theorem optimal_pair (hz : Measurable Z) (hw : Measurable W) (hy : Measurable Y)
    (hi : Integrable (fun ω => ‖Z ω‖^2) μ)
    (hj : Integrable (fun ω => ‖W ω - Y ω‖^2) μ)
    (hp : Partner (heatLaw t (μ.map Y)) r H) (q : ℝ) :
    PairPlan (observation μ Z W t) ((normal l q).prod (normal m r))
      (minimum (μ.map (fun ω => (Z ω,Y ω))) q)
      (2 * ((∫ ω, ‖W ω - Y ω‖^2 ∂μ) + H)) := by
  let L := fun ω => (Z ω,Y ω)
  have hl : Measurable L := hz.prodMk hy
  have : IsProbabilityMeasure (μ.map L) :=
    (Measure.isProbabilityMeasure_map_iff hl.aemeasurable).mpr inferInstance
  obtain ⟨κ,hκ,hf,hopt⟩ := gaussian_extension (P := μ) hl hi q
  let ρ := μ ⊗ₘ κ.comap L hl
  have he : ρ.map (Y ∘ Prod.fst) = μ.map Y := by
    erw [← Measure.map_map hy measurable_fst,hf.map_eq]
  have hn : MeasurePreserving (fun z => (Y z.1,z.2)) ρ
      ((ρ.map (Y ∘ Prod.fst)).prod (normal l q)) := by
    refine ⟨(hy.comp measurable_fst).prodMk measurable_snd,?_⟩
    rw [he]
    have h := hopt.independent
    rw [Measure.map_map (measurable_snd.prodMap measurable_id) (hl.prodMap measurable_id)] at h
    unfold L at h
    rw [Measure.snd_map_prodMk hz hy] at h
    exact h
  have hm : Measurable (fun z : (Space l × Space m) × Space l => ‖z.1.1 - z.2‖^2) := by fun_prop
  have hfin : Integrable (fun z => ‖Z z.1 - z.2‖^2) ρ :=
    (integrable_map_measure hm.aestronglyMeasurable (hl.prodMap measurable_id).aemeasurable).mp hopt.finite
  have hc : minimum (μ.map L) q = ∫ z, ‖Z z.1 - z.2‖^2 ∂ρ := by
    rw [attained _ _ hopt,LowTransport.cost,integral_map
      (hl.prodMap measurable_id).aemeasurable (by fun_prop)]
    rfl
  rw [← he] at hp
  have h := heat_plan t (hz.comp hf.measurable) (hw.comp hf.measurable)
    (hy.comp hf.measurable) hn hfin (hf.integrable_comp_of_integrable hj) hp
  erw [observation_map t hf hz hw, ← hc] at h
  erw [hf.hasLaw.integral_comp hj.aestronglyMeasurable] at h
  exact h

end Six.CrossWeak
