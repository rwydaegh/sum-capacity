import Six.DirectSimResample
import Six.DirectSimTopup

/-! Keep the low observation in the joint law while replacing pilot
coordinates and combining independent increments on the weak axes. -/

noncomputable section
namespace Six.DirectSim

open MeasureTheory ProbabilityTheory Letters.Channel GaussianInputs HeatBlocks

variable {n l m q p : ℕ} {Ω A B : Type} [MeasurableSpace Ω] [MeasurableSpace A]
    [MeasurableSpace B] {μ : Measure Ω} [IsProbabilityMeasure μ] {α : Measure A}
    [IsProbabilityMeasure α] {M : Ω → A} {Z : Ω → Space n} {θ : ℝ}
    {F : Space n × Space q → Space n} {G : Space q → Space l}
    {H : A × Space n → B}

theorem keep_refreshed (u : ℕ) (r : ℝ)
    (hp : MeasurePreserving (fun ω => (M ω,Z ω)) μ (α.prod (stdGaussian (Space n))))
    (hf : MeasurePreserving F ((stdGaussian (Space n)).prod (normal q θ)) (normal n θ))
    (hg : MeasurePreserving G (normal q 1) (normal l 1))
    (hh : Measurable H) :
    MeasurePreserving (fun z : ((Ω × Space u) × Space q) × Space q =>
        (H (M z.1.1.1, F (Z z.1.1.1,z.1.2)), G z.2))
      (((μ.prod (normal u r)).prod (normal q θ)).prod (normal q 1))
      ((μ.map (fun ω => H (M ω,Real.sqrt θ • Z ω))).prod (normal l 1)) := by
  have hn : MeasurePreserving (fun z : Space n => Real.sqrt θ • z)
      (stdGaussian (Space n)) (normal n θ) := ⟨measurable_id.const_smul (Real.sqrt θ),rfl⟩
  have hl := ((MeasurePreserving.id α).prod hn).comp hp
  have hH : MeasurePreserving H (α.prod (normal n θ))
      (μ.map (fun ω => H (M ω,Real.sqrt θ • Z ω))) := by
    refine ⟨hh,?_⟩
    rw [← hl.map_eq,Measure.map_map hh hl.measurable]
    rfl
  have h₀ : MeasurePreserving Prod.fst ((normal l 1).prod (normal u r)) (normal l 1) :=
    ⟨measurable_fst, Measure.fst_prod⟩
  exact (hH.prod h₀).comp (readings_joint (normal u r) hp hf hg)

section Add

variable {ι : Type} [MeasurableSpace ι] {π : Measure ι} [IsProbabilityMeasure π]
    {X : Ω → (Space l × Space m) × Space p} {U : Ω → Space l}
    {Y : ι → (Space l × Space m) × Space p}
    (N : Measure (Space m)) [IsProbabilityMeasure N]
    (R : Measure (Space p)) [IsProbabilityMeasure R] (V : Fin l → ℝ)

theorem keep_aggregate (hV : ∀ i, 1 ≤ V i) (hy : Measurable Y)
    (hp : MeasurePreserving (fun ω => (X ω,U ω)) μ ((π.map Y).prod (normal l 1))) :
    ((μ.map (fun ω => (((X ω).1.1 + U ω,(X ω).1.2),(X ω).2))).prod
      (((gaussian (basis l) (fun i => V i - 1)).prod N).prod R)).map (fun z => z.1 + z.2) =
      (π.prod (((gaussian (basis l) V).prod N).prod R)).map (fun z => Y z.1 + z.2) := by
  let L := normal l 1
  let K := gaussian (basis l) (fun i => V i-1)
  let D := (K.prod N).prod R
  let ρ := π.map Y
  let : IsProbabilityMeasure ρ :=
    (Measure.isProbabilityMeasure_map_iff hy.aemeasurable).mpr inferInstance
  have he := FineBlock.gaussian_add (basis l) (fun _ => 1) (fun i => V i - 1)
    (fun _ => zero_le_one) (fun i => sub_nonneg.mpr (hV i))
  simp only [add_sub_cancel, FineBlock.gaussian_const] at he
  have hn := (he.prod (MeasurePreserving.id N)).comp
    ((measurePreserving_prodAssoc L K N).symm MeasurableEquiv.prodAssoc)
  have hk := (hn.prod (MeasurePreserving.id R)).comp
    ((measurePreserving_prodAssoc L (K.prod N) R).symm MeasurableEquiv.prodAssoc)
  have hh := ((MeasurePreserving.id ρ).prod hk).comp
    ((measurePreserving_prodAssoc ρ L D).comp (hp.prod (MeasurePreserving.id D)))
  have ht := hp.measurable
  have hf : Measurable (fun ω => (((X ω).1.1 + U ω,(X ω).1.2),(X ω).2)) :=
    ((ht.fst.fst.fst.add ht.snd).prodMk ht.fst.fst.snd).prodMk ht.fst.snd
  have hm := Measure.map_prod_map μ D hf measurable_id
  rw [Measure.map_id] at hm
  let E := (Space l × Space m) × Space p
  have ha : Measurable (fun z : E × E => z.1 + z.2) := measurable_fst.add measurable_snd
  have hx := Measure.map_prod_map π (((gaussian (basis l) V).prod N).prod R) hy measurable_id
  rw [Measure.map_id] at hx
  have hu := congrArg (Measure.map (fun z : E × E => z.1 + z.2)) hx
  rw [Measure.map_map ha (hy.prodMap measurable_id)] at hu
  refine Eq.trans ?_ hu
  change ((μ.map _).prod D).map _ = (ρ.prod _).map _
  rw [hm,Measure.map_map ha (hf.prodMap measurable_id),← hh.map_eq,
    Measure.map_map ha hh.measurable]
  congr 1
  funext z
  exact Prod.ext (Prod.ext (add_assoc _ _ _) rfl) rfl

end Add

end Six.DirectSim
