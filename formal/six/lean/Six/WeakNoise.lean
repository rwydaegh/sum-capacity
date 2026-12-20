import Six.LowPartner
import Six.HotAugment

/-! # Adding noise to the first transport plan

Add the same increment to the weak output and its Gaussian partner.
Their distance stays fixed. The new partner remains independent of
any observation obtained from the other outputs and independent noise.
-/

noncomputable section
namespace Six.WeakNoise

open Letters.Channel GaussianInputs Concatenation MeasureTheory ProbabilityTheory LowTransport

variable {l : ℕ} {A B C : Type} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
  (μ : Measure (Space l × A)) [IsProbabilityMeasure μ]
  (ν : Measure B) [IsProbabilityMeasure ν] (F : A × B → C)
  {q r : ℝ} {π : Measure ((Space l × A) × Space l)} [IsProbabilityMeasure π]

def read (r : ℝ) :=
  (μ.prod (ν.prod (normal l r))).map (fun z => (z.1.1 + z.2.2, F (z.1.2,z.2.1)))

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem read_meas (hF : Measurable F) :
    Measurable (fun z : (Space l × A) × (B × Space l) => (z.1.1 + z.2.2, F (z.1.2,z.2.1))) :=
  (measurable_fst.fst.add measurable_snd.snd).prodMk
    (hF.comp (measurable_fst.snd.prodMk measurable_snd.fst))

omit [IsProbabilityMeasure μ] in
theorem marginal (hF : Measurable F) :
    (read μ ν F r).snd = (μ.snd.prod ν).map F := by
  have hh := Measure.map_prod_map μ (ν.prod (normal l r)) measurable_snd measurable_fst
  rw [← Measure.snd, ← Measure.fst, Measure.fst_prod] at hh
  rw [read,Measure.snd,Measure.map_map measurable_snd (read_meas (l := l) F hF),
    hh,Measure.map_map hF (measurable_snd.prodMap measurable_fst)]
  rfl

theorem extend (hF : Measurable F) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (hp : LowTransport.Plan μ (normal l q) π)
    (hi : Integrable (fun z => ‖z.1.1-z.2‖^2) π) :
    ∃ γ, IsProbabilityMeasure γ ∧ LowTransport.Plan (read μ ν F r) (normal l (q+r)) γ ∧
      Integrable (fun z => ‖z.1.1-z.2‖^2) γ ∧ cost γ = cost π := by
  let ρ := ν.prod (normal l r)
  let G (z : ((Space l × A) × Space l) × (B × Space l)) :=
    ((z.1.1.1 + z.2.2,F (z.1.1.2,z.2.1)),z.1.2 + z.2.2)
  have hG : Measurable G := by unfold G; fun_prop
  have hm : Measurable (fun z : (Space l × C) × Space l => ‖z.1.1-z.2‖^2) := by fun_prop
  have he : (fun z => ‖(G z).1.1-(G z).2‖^2) =
      fun z => ‖z.1.1.1-z.1.2‖^2 := by simp only [G,add_sub_add_right_eq_sub]
  refine ⟨(π.prod ρ).map G, (Measure.isProbabilityMeasure_map_iff hG.aemeasurable).mpr
    inferInstance, ⟨?_,?_⟩,?_,?_⟩
  · have hf : MeasurePreserving Prod.fst π μ := ⟨measurable_fst,hp.obs⟩
    have h := hf.prod (MeasurePreserving.id ρ)
    rw [Measure.fst, Measure.map_map measurable_fst hG, read]
    change _ = (μ.prod ρ).map _
    rw [← h.map_eq, Measure.map_map (read_meas (l := l) F hF) h.measurable]
    rfl
  · have h : MeasurePreserving (Prod.map Prod.snd id) π (μ.snd.prod (normal l q)) :=
      ⟨measurable_snd.prodMap measurable_id,hp.independent⟩
    have hs := ((hF.measurePreserving (μ.snd.prod ν)).prod (HotAugment.normal_add l hq hr)).comp
      ((regroup_law μ.snd (normal l q) ν (normal l r)).comp (h.prod (MeasurePreserving.id ρ)))
    rw [Measure.map_map (measurable_snd.prodMap measurable_id) hG,marginal μ ν F hF]
    exact hs.map_eq
  · rw [integrable_map_measure hm.aestronglyMeasurable hG.aemeasurable]
    change Integrable (fun z => ‖(G z).1.1-(G z).2‖^2) _
    rw [he]
    exact hi.comp_fst ρ
  · rw [cost, integral_map hG.aemeasurable hm.aestronglyMeasurable, he]
    have h : MeasurePreserving Prod.fst (π.prod ρ) π := ⟨measurable_fst,Measure.fst_prod⟩
    exact h.hasLaw.integral_comp hi.aestronglyMeasurable

end Six.WeakNoise
