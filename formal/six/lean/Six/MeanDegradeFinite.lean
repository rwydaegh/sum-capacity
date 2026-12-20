import Six.MeanDegradeStart

/-! Finiteness of the initial divergence from two fresh increments.
The high side observation may depend on both unheated signals. -/

noncomputable section
namespace Six.MeanDegrade

open MeasureTheory ProbabilityTheory InformationTheory Letters Letters.Channel GaussianInputs
  Real HeatBlocks
open scoped ENNReal RealInnerProductSpace

variable {Ω α : Type} [MeasurableSpace Ω] [MeasurableSpace α] [StandardBorelSpace α]
    [Nonempty α] {n l : ℕ} (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : Ω → α} {Y : Ω → Space n} {q t : ℝ}

def extend (X : Ω → α) (Y : Ω → Space n) (t : ℝ) :=
  (μ.prod (normal n t)).map (fun z => (Y z.1+z.2,X z.1))

omit [StandardBorelSpace α] [Nonempty α] in
theorem extend_meas (hx : Measurable X) (hy : Measurable Y) :
    Measurable (fun z : Ω × Space n => (Y z.1+z.2,X z.1)) :=
  ((hy.comp measurable_fst).add measurable_snd).prodMk (hx.comp measurable_fst)

omit [StandardBorelSpace α] [Nonempty α] in
theorem extend_probability (hx : Measurable X) (hy : Measurable Y) (t : ℝ) :
    IsProbabilityMeasure (extend μ X Y t) :=
  (Measure.isProbabilityMeasure_map_iff (extend_meas hx hy).aemeasurable).mpr inferInstance

omit [StandardBorelSpace α] [Nonempty α] in
theorem extend_moment (hx : Measurable X) (hy : Measurable Y) (hi : MemLp Y 2 μ) (t : ℝ) :
    MemLp Prod.fst 2 (extend μ X Y t) := by
  have hn : MemLp id 2 (normal n t) :=
    (memLp_two_iff_integrable_sq_norm measurable_id.aestronglyMeasurable).mpr (normal_energy _ _)
  rw [memLp_two_iff_integrable_sq_norm measurable_fst.aestronglyMeasurable, extend,
    integrable_map_measure (by fun_prop) (extend_meas hx hy).aemeasurable]
  exact ((hi.comp_fst (normal n t)).add (hn.comp_snd μ)).norm.integrable_sq

theorem extend_finite (ρ : Measure α) [IsProbabilityMeasure ρ]
    (hx : Measurable X) (hy : Measurable Y) (hi : MemLp Y 2 μ)
    (ht : 0 < t) (hq : 0 < q) (hk : klDiv (μ.map X) ρ ≠ ∞) :
    klDiv (extend μ X Y t) ((normal n q).prod ρ) ≠ ∞ := by
  let e := EuclideanSpace.basisFun (Fin n) ℝ
  let : IsProbabilityMeasure (extend μ X Y t) := extend_probability μ hx hy _
  have he := HeatShift.coupled_normal μ ρ hx hy ht hi.norm.integrable_sq
  have hs : klDiv (extend μ X Y t) ((normal n t).prod ρ) ≠ ∞ := by
    rw [← HeatShift.swap,Measure.prod_swap,extend,
      Measure.map_map measurable_swap (extend_meas hx hy)]
    exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hk,ENNReal.ofReal_ne_top⟩) he
  have hj (i : Fin n) : Integrable (fun z => ⟪e i,z⟫^2) (extend μ X Y t).fst := by
    rw [Measure.fst,integrable_map_measure (by fun_prop) measurable_fst.aemeasurable]
    exact ((extend_moment μ hx hy hi t).const_inner (𝕜 := ℝ) (e i)).integrable_sq
  rw [← FineBlock.gaussian_const e q]
  exact (reference_joint e _ ρ (fun _ => t) (fun _ => q) (fun _ => ht)
    (fun _ => hq) hj (by rwa [FineBlock.gaussian_const])).1

end Six.MeanDegrade
