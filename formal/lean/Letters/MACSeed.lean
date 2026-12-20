import Letters.Channel
import Mathlib.Probability.Kernel.Representation

/-! Private randomness for the multiple-access formulation. A common
label and an independent uniform seed generate the same joint law of
the label and the signal, even for an arbitrary finite-energy input. -/

noncomputable section

namespace Letters.Channel

open MeasureTheory ProbabilityTheory Smoothed

variable {n : ℕ}

namespace Input

/-- The private seed is uniform and independent of the common label.
The signal is a deterministic function of these two variables. -/
def Seeded (x : Input n) : Prop :=
  ∃ U : x.Ω → unitInterval, Measurable U ∧ IndepFun U x.label x.μ ∧ x.μ.map U = volume ∧
    ∃ f : x.W × unitInterval → Space n, Measurable f ∧ ∀ z, x.X z = f (x.label z, U z)

variable (x : Input n)

private def seedLaw : Measure (x.W × unitInterval) := (x.μ.map x.label).prod volume

private instance seedLaw_probability : IsProbabilityMeasure x.seedLaw := by
  have : IsProbabilityMeasure (x.μ.map x.label) :=
    (Measure.isProbabilityMeasure_map_iff x.measurable_label.aemeasurable).mpr inferInstance
  unfold seedLaw
  infer_instance

/-- Sample the conditional law given each label and integrate the
resulting kernel against the original label distribution. -/
private theorem exists_draw :
    ∃ f : x.W × unitInterval → Space n, Measurable f ∧
      x.seedLaw.map (fun p => (p.1, f p)) = x.μ.map (fun z => (x.label z, x.X z)) := by
  obtain ⟨f, hf, he⟩ :=
    Kernel.exists_measurable_map_eq_unitInterval (condDistrib x.X x.label x.μ)
  refine ⟨Function.uncurry f, hf, ?_⟩
  rw [← compProd_map_condDistrib x.measurable_label.aemeasurable x.measurable_X.aemeasurable]
  have hm := measurable_fst.prodMk hf
  ext s hs
  rw [seedLaw, Measure.map_apply hm hs, Measure.prod_apply (hm hs), Measure.compProd_apply hs]
  apply lintegral_congr
  intro w
  have hw : Measurable (f w) := hf.comp (measurable_const.prodMk measurable_id)
  rw [← he w, Measure.map_apply hw (hs.preimage measurable_prodMk_left)]
  rfl

private def draw : x.W × unitInterval → Space n := x.exists_draw.choose

private theorem draw_measurable : Measurable x.draw := x.exists_draw.choose_spec.1

private theorem draw_law : x.seedLaw.map x.draw = x.μ.map x.X := by
  have h := congrArg Measure.snd x.exists_draw.choose_spec.2
  rw [Measure.snd_map_prodMk measurable_fst x.exists_draw.choose_spec.1,
    Measure.snd_map_prodMk x.measurable_label x.measurable_X] at h
  exact h

/-- An equivalent channel input on the product of the label space and
a single unit interval. Its original sample space need not be standard Borel. -/
def withSeed : Input n where
  Ω := x.W × unitInterval
  μ := x.seedLaw
  W := x.W
  label := Prod.fst
  X := x.draw
  measurable_label := measurable_fst
  measurable_X := x.draw_measurable
  energy := by
    have hm : Measurable (fun z : Space n => ‖z‖ ^ 2) := measurable_id.norm.pow_const 2
    have hi : Integrable (fun z => ‖z‖ ^ 2) (x.μ.map x.X) :=
      (integrable_map_measure hm.aestronglyMeasurable x.measurable_X.aemeasurable).mpr x.energy
    rw [← x.draw_law] at hi
    exact hi.comp_measurable x.draw_measurable

theorem withSeed_seeded : x.withSeed.Seeded := by
  have : IsProbabilityMeasure (x.μ.map x.label) :=
    (Measure.isProbabilityMeasure_map_iff x.measurable_label.aemeasurable).mpr inferInstance
  refine ⟨Prod.snd, measurable_snd, ?_, ?_, x.draw, x.draw_measurable, fun _ => rfl⟩
  · exact (indepFun_prod (μ := x.μ.map x.label) (ν := (volume : Measure unitInterval))
      measurable_id measurable_id).symm
  · exact (measurePreserving_snd (μ := x.μ.map x.label) (ν := (volume : Measure unitInterval))).map_eq

theorem withSeed_joint :
    x.withSeed.μ.map (fun z => (x.withSeed.label z, x.withSeed.X z)) =
      x.μ.map (fun z => (x.label z, x.X z)) :=
  x.exists_draw.choose_spec.2

theorem withSeed_power : x.withSeed.power = x.power := by
  have hm : Measurable (fun z : Space n => ‖z‖ ^ 2) := measurable_id.norm.pow_const 2
  change (∫ z, ‖x.draw z‖ ^ 2 ∂x.seedLaw) / n = (∫ z, ‖x.X z‖ ^ 2 ∂x.μ) / n
  rw [← integral_map x.draw_measurable.aemeasurable hm.aestronglyMeasurable,
    x.draw_law, integral_map x.measurable_X.aemeasurable hm.aestronglyMeasurable]

end Input

section Invariance

variable {Ω Γ A W : Type} [MeasurableSpace Ω] [MeasurableSpace Γ]
    [MeasurableSpace A] [MeasurableSpace W] {μ : Measure Ω} {ν : Measure Γ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

/-- Pulling a label and a signal back along two maps with the same
distribution gives exactly the same conditional smoothed entropy. -/
theorem entropyGiven_of_map_eq {f : Ω → A} {g : Γ → A}
    (hf : Measurable f) (hg : Measurable g) (he : μ.map f = ν.map g)
    {L : A → W} {Y : A → Space n} (hL : Measurable L) (hY : Measurable Y) :
    entropyGiven μ (L ∘ f) (Y ∘ f) = entropyGiven ν (L ∘ g) (Y ∘ g) := by
  have ha : μ.map (L ∘ f) = ν.map (L ∘ g) := by
    rw [← Measure.map_map hL hf, he, Measure.map_map hL hg]
  have hb : condDistrib (Y ∘ f) (L ∘ f) μ = condDistrib (Y ∘ g) (L ∘ g) ν := by
    rw [condDistrib, condDistrib]
    congr 1
    change μ.map ((fun z => (L z, Y z)) ∘ f) = ν.map ((fun z => (L z, Y z)) ∘ g)
    rw [← Measure.map_map (hL.prodMk hY) hf, he, Measure.map_map (hL.prodMk hY) hg]
  rw [entropyGiven, entropyGiven, ha, hb]

end Invariance

private def Input.labelSignal (x : Input n) (z : x.Ω) := (x.label z, x.X z)

private theorem Input.labelSignal_measurable (x : Input n) : Measurable x.labelSignal :=
  x.measurable_label.prodMk x.measurable_X

private theorem seed_pair (x y : Input n) :
    (x.withSeed.μ.prod y.withSeed.μ).map
      (Prod.map x.withSeed.labelSignal y.withSeed.labelSignal) =
    (x.μ.prod y.μ).map (Prod.map x.labelSignal y.labelSignal) := by
  rw [← Measure.map_prod_map _ _ x.withSeed.labelSignal_measurable y.withSeed.labelSignal_measurable,
    ← Measure.map_prod_map _ _ x.labelSignal_measurable y.labelSignal_measurable]
  exact congrArg₂ Measure.prod x.withSeed_joint y.withSeed_joint

private theorem seed_entropy (x y : Input n) {W : Type} [MeasurableSpace W]
    {L : (x.W × Space n) × (y.W × Space n) → W}
    {Y : (x.W × Space n) × (y.W × Space n) → Space n}
    (hL : Measurable L) (hY : Measurable Y) :
    entropyGiven (x.withSeed.μ.prod y.withSeed.μ)
      (L ∘ Prod.map x.withSeed.labelSignal y.withSeed.labelSignal)
      (Y ∘ Prod.map x.withSeed.labelSignal y.withSeed.labelSignal) =
    entropyGiven (x.μ.prod y.μ) (L ∘ Prod.map x.labelSignal y.labelSignal)
      (Y ∘ Prod.map x.labelSignal y.labelSignal) :=
  entropyGiven_of_map_eq
    (x.withSeed.labelSignal_measurable.prodMap y.withSeed.labelSignal_measurable)
    (x.labelSignal_measurable.prodMap y.labelSignal_measurable) (seed_pair x y) hL hY

theorem output_withSeed (a : ℝ) (x y : Input n) (u v : Bool) :
    output a x.withSeed y.withSeed u v = output a x y u v := by
  have hY : Measurable (fun z : (x.W × Space n) × (y.W × Space n) => z.1.2 + a • z.2.2) :=
    measurable_fst.snd.add (measurable_snd.snd.const_smul a)
  cases u <;> cases v
  · have h := seed_entropy x y (measurable_const (a := ())) hY
    exact h
  · have h := seed_entropy x y measurable_snd.fst hY
    exact h
  · have h := seed_entropy x y measurable_fst.fst hY
    exact h
  · have h := seed_entropy x y (measurable_fst.fst.prodMk measurable_snd.fst) hY
    exact h

theorem residual_withSeed (a : ℝ) (x y : Input n) :
    residual a x.withSeed y.withSeed = residual a x y := by
  have h := seed_entropy x y measurable_snd.fst (measurable_snd.snd.const_smul a)
  exact h

theorem row_withSeed (a : ℝ) (x y : Input n) (u v : Bool) :
    row a x.withSeed y.withSeed u v = row a x y u v := by
  rw [row, output_withSeed, residual_withSeed, row]

/-- One seed per sender works simultaneously at both receivers for all
four choices of side information. -/
theorem rows_withSeed (a b : ℝ) (x y : Input n) :
    rows a b x.withSeed y.withSeed = rows a b x y := by
  simp only [rows, row_withSeed]

end Letters.Channel
