import Six.CrossWeakRead

/-! # Couplings of a pair of receiver blocks -/

noncomputable section
namespace Six.CrossWeak

open MeasureTheory ProbabilityTheory Letters.Channel GaussianInputs

variable {l m : ℕ}

local notation "E" => Space l × Space m

inductive Move (P Q : Measure (E)) (K : ℝ) : Prop
  | intro {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (X Y : Ω → E) (hx : MeasurePreserving X μ P) (hy : MeasurePreserving Y μ Q)
      (hz : Integrable (fun ω => ‖(X ω).1 - (Y ω).1‖^2) μ)
      (hw : Integrable (fun ω => ‖(X ω).2 - (Y ω).2‖^2) μ)
      (hc : (∫ ω, ‖(X ω).1 - (Y ω).1‖^2 ∂μ) +
        (∫ ω, ‖(X ω).2 - (Y ω).2‖^2 ∂μ) ≤ K) : Move P Q K

variable {ι κ : Type} [MeasurableSpace ι] [MeasurableSpace κ]
    [Fintype ι] [Fintype κ] [MeasurableSingletonClass ι] [MeasurableSingletonClass κ]
    (μ : Measure ι) (ν : Measure κ) (L : Measure (Space l)) (N : Measure (Space m))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure L]
    [IsProbabilityMeasure N] (Z : ι → Space l) (W : ι → Space m)
    (X Y : κ → Space l) (U V : κ → Space m) {K : ℝ}

/-- The direct word and all the added Gaussian noises are identical
on both sides. Only the interfering word changes. -/
theorem move_pair (hk : (∫ i, ‖X i - Y i‖^2 ∂ν) + (∫ i, ‖U i - V i‖^2 ∂ν) ≤ K) :
    Move (pair (μ.prod ν) (fun z => Z z.1 + X z.2) (fun z => W z.1 + U z.2) L N)
      (pair (μ.prod ν) (fun z => Z z.1 + Y z.2) (fun z => W z.1 + V z.2) L N) K := by
  let ρ := (μ.prod ν).prod (L.prod N)
  have hp : MeasurePreserving (fun z => z.1.2) ρ ν :=
    (measurePreserving_snd (μ := μ) (ν := ν)).comp measurePreserving_fst
  have ha : Integrable (fun i => ‖X i - Y i‖^2) ν := Integrable.of_finite
  have hb : Integrable (fun i => ‖U i - V i‖^2) ν := Integrable.of_finite
  refine Move.intro ρ
    (fun z => (Z z.1.1 + X z.1.2 + z.2.1, W z.1.1 + U z.1.2 + z.2.2))
    (fun z => (Z z.1.1 + Y z.1.2 + z.2.1, W z.1.1 + V z.1.2 + z.2.2))
    ⟨pair_meas (fun z : ι × κ => Z z.1 + X z.2) (fun z => W z.1 + U z.2) (measurable_of_finite _) (measurable_of_finite _),rfl⟩
    ⟨pair_meas (fun z : ι × κ => Z z.1 + Y z.2) (fun z => W z.1 + V z.2) (measurable_of_finite _) (measurable_of_finite _),rfl⟩ ?_ ?_ ?_
  all_goals simp only [add_sub_add_right_eq_sub,add_sub_add_left_eq_sub]
  · exact hp.integrable_comp_of_integrable ha
  · exact hp.integrable_comp_of_integrable hb
  · exact (congrArg₂ (· + ·) (hp.hasLaw.integral_comp ha.aestronglyMeasurable)
      (hp.hasLaw.integral_comp hb.aestronglyMeasurable)).trans_le hk

end Six.CrossWeak
