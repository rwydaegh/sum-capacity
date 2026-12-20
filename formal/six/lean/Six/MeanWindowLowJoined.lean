import Six.MeanWindowLowMoment
import Six.MeanDegradeJoined

/-! Marginal estimates for the original readings and the two partners
suffice for a joint bound on the displacement. -/

noncomputable section
namespace Six.MeanWindowLow
open MeasureTheory ProbabilityTheory Letters Letters.Channel Real Finset
open scoped RealInnerProductSpace

open GaussianInputs CostLow

variable {c h r : ℕ} {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → Space c × Space r} {U : Ω → Space h}
    {g q t K : ℝ} (J : Joined μ X U q t K)

theorem joined (hx : Measurable X) (hg : 0 ≤ g)
    (u : Space c) (v : Space h) {A B C D : Ω → ℝ}
    (hn₀ : Moment (normal c q) g (fun z => ⟪u,z⟫) (1/1000 * ‖u‖^2))
    (hm₀ : Moment (normal h t) g (fun z => ⟪v,z⟫) (1/1000 * ‖v‖^2))
    (ha : Moment μ g A (3/4*(‖u‖^2+‖v‖^2)))
    (hb : Moment μ g B (1/1000 * ‖u‖^2)) (hc : Moment μ g C (1/1000 * ‖v‖^2))
    (hd : Moment μ g D (1/1000 * ‖v‖^2))
    (heq : ∀ ω, ⟪u,(X ω).1⟫ + ⟪v,U ω⟫ = A ω + B ω + C ω + D ω) :
    g * (∫ z, (⟪u,(X z.1.1).1 - z.2⟫ + ⟪v,U z.1.1 - z.1.2⟫)^2 ∂J.law) ≤
      ‖u‖^2 + ‖v‖^2 := by
  let : IsProbabilityMeasure (μ.map X) :=
    (Measure.isProbabilityMeasure_map_iff hx.aemeasurable).mpr inferInstance
  have hn : MeasurePreserving Prod.snd J.law (normal c q) :=
    (measurePreserving_snd (μ := (μ.map X).snd) (ν := normal c q)).comp
      (measurePreserving_fst.comp J.product)
  have hm : MeasurePreserving (fun z => z.1.2) J.law (normal h t) :=
    (measurePreserving_snd (μ := μ.map X) (ν := normal h t)).comp J.low
  refine combine (sq_nonneg _) (sq_nonneg _) hg (ha.comp J.original) (hb.comp J.original)
    (hc.comp J.original) (hd.comp J.original) (hn₀.comp hn)
    (hm₀.comp hm) (fun z => ?_)
  simp only [inner_sub_right,← heq]
  ring

end Six.MeanWindowLow
