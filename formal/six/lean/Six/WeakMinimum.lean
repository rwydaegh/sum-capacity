import Six.WeakBudget

/-! # Choosing the two costs before coupling the senders

The minimum depends only on the joint observation law. The allowance
on the common low coordinates depends only on the measured row data.
Both senders can therefore fix their costs before either comparison
uses the other sender's minimizing plan.
-/

noncomputable section
namespace Six.WeakNoise

open Letters.Channel GaussianInputs MeasureTheory ProbabilityTheory Comparison
  FrameBridge FrameCov Frames Finset CostLow TerminalRows WeakTransport LowTransport
open scoped Classical

variable {l m p : ℕ} (σ : Measure (Space l × Space m)) (q : ℝ)

/-- Only feasible plans enter the minimum. -/
def minimum := sInf {c | ∃ π, LowTransport.Plan σ (normal l q) π ∧ cost π = c}

theorem nonnegative : 0 ≤ minimum σ q := by
  apply Real.sInf_nonneg
  rintro _ ⟨π,_,rfl⟩
  exact integral_nonneg fun _ => sq_nonneg _

theorem attained [IsProbabilityMeasure σ] {π : Measure ((Space l × Space m) × Space l)}
    (hp : Optimal σ (normal l q) π) : minimum σ q = cost π := by
  apply IsLeast.csInf_eq
  refine ⟨⟨π,hp.toPlan,rfl⟩,?_⟩
  rintro _ ⟨γ,hγ,rfl⟩
  have hh : IsProbabilityMeasure γ := by
    have hu := congrArg (fun m => m Set.univ) hγ.obs
    simp only [Measure.fst,Measure.map_apply measurable_fst MeasurableSet.univ,
      Set.preimage_univ,measure_univ] at hu
    exact ⟨hu⟩
  exact hp.minimal γ hh hγ

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {L : Ω → Space l × Space m} {U : Ω → Space p} {v : Reference} {k : Constants}
    {f : Frame} {i z : Row} {q : ℝ}

theorem joint (J : Joined μ L U q (1+v.p) (allowance v k f i z))
    (hL : Measurable L) (hg : 0 ≤ v.g)
    (ht : i.T = minimum (μ.map L) q)
    (he : i.EL = v.g*(1+v.p)*allowance v k f i z) :
    i.T = cost (J.law.map (projection L)) ∧
    v.g * (∫ w, ‖U w.1.1-w.1.2‖^2 ∂J.law) ≤ i.EL ∧
    v.g * (∫ w, ‖(L w.1.1).1-w.2‖^2 + ‖U w.1.1-w.1.2‖^2 ∂J.law) ≤ v.g*i.T + i.EL := by
  let : IsProbabilityMeasure (μ.map L) :=
    (Measure.isProbabilityMeasure_map_iff hL.aemeasurable).mpr inferInstance
  have h := ht.trans (attained _ _ J.plan)
  exact ⟨h, (J.scaled hg).trans_eq he.symm, by
    rw [he]; exact J.scaled_total hL hg J.plan h.symm.le⟩

end Six.WeakNoise
