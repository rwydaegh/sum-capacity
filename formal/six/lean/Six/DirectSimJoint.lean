import Six.LowShift

/-! A change of side signal with an additive map and independent noise
preserves the full joint experiment, including the unmodified reading. -/

noncomputable section
namespace Six.DirectSim

open MeasureTheory ProbabilityTheory Letters.Channel LowShift

variable {ι : Type} [MeasurableSpace ι] {l m p u : ℕ} (μ : Measure ι)
    [IsProbabilityMeasure μ] (N : Measure (Space u)) [IsProbabilityMeasure N]
    (L : Measure (Space p)) [IsProbabilityMeasure L]
    (T Q : Measure (Space l × Space m)) [IsProbabilityMeasure T]
    {X : ι → Space u} {Y : ι → Space p} {F : Space u → Space l × Space m}

theorem simulate_joint (hx : Measurable X) (hy : Measurable Y) (hf : Measurable F)
    (ha : ∀ x y, F (x+y) = F x + F y)
    (hp : MeasurePreserving (fun z => F z.1 + z.2) (N.prod T) Q) :
    simulate ((μ.prod (N.prod L)).map (fun z => (X z.1+z.2.1,Y z.1+z.2.2))) T
        (fun z => F z.1 + z.2) =
      (μ.prod (Q.prod L)).map (fun z => (F (X z.1) + z.2.1,Y z.1+z.2.2)) := by
  have hr : MeasurePreserving
      (fun z : (Space u × Space p) × (Space l × Space m) => ((z.1.1,z.2),z.1.2))
      ((N.prod L).prod T) ((N.prod T).prod L) :=
    (measurePreserving_prodAssoc N T L).symm.comp
      (((MeasurePreserving.id N).prod Measure.measurePreserving_swap).comp
        (measurePreserving_prodAssoc N L T))
  have hs := ((MeasurePreserving.id μ).prod ((hp.prod (MeasurePreserving.id L)).comp hr)).comp
    (measurePreserving_prodAssoc μ (N.prod L) T)
  have hm : Measurable (fun z : ι × Space u × Space p => (X z.1+z.2.1,Y z.1+z.2.2)) :=
    ((hx.comp measurable_fst).add measurable_snd.fst).prodMk
      ((hy.comp measurable_fst).add measurable_snd.snd)
  have ht : Measurable (fun z : ι × (Space l × Space m) × Space p =>
      (F (X z.1) + z.2.1,Y z.1+z.2.2)) :=
    ((hf.comp (hx.comp measurable_fst)).add measurable_snd.fst).prodMk
      ((hy.comp measurable_fst).add measurable_snd.snd)
  have he := Measure.map_prod_map (μ.prod (N.prod L)) T hm measurable_id
  rw [Measure.map_id] at he
  rw [simulate,he,Measure.map_map (sim_meas (m := p) _ hp.measurable)
    (hm.prodMap measurable_id),← hs.map_eq,Measure.map_map ht hs.measurable]
  congr 1
  funext z
  exact Prod.ext ((congrArg (· + z.2) (ha _ _)).trans (add_assoc _ _ _)) rfl

end Six.DirectSim
