import Six.EntranceRealDrawMoments
import Six.EntranceRealClassCost
import Six.EntranceRealDrawLaw

/-! The second moment on each row can be evaluated before disclosure.
Revealing extra labels changes the conditional scores but leaves these
unconditional powers unchanged. -/

noncomputable section
namespace Six.EntranceReal.Classes

open MeasureTheory ProbabilityTheory HeatBlocks Letters Letters.Entropy
  Letters.Channel Comparison Comparison.TwoRows HighExtras Finset Label
open scoped ENNReal ProbabilityTheory RealInnerProductSpace Classical

variable {ι κ Ω W : Type} [Fintype ι] [Fintype κ]
    [MeasurableSpace Ω] {n l m : ℕ} (a : Classes ι κ (Space n) Ω)
    [MeasurableSpace ι] [MeasurableSingletonClass ι] [MeasurableSpace W]

local notation "D" => (Ω × ι) × Space n

omit [MeasurableSpace ι] [MeasurableSingletonClass ι] in
theorem energy_integrable (i : κ) :
    Integrable (fun w => energy a.e (a.q w) (a.X w) i) a.μ := by
  let := a.prob
  let y (p : ι → ℝ) (j : ι) := a.x j - ∑ r, p r • a.x r
  have hc (j : ι) : Continuous (fun p => y p j) := by
    unfold y
    fun_prop
  let f (p : ι → ℝ) := ∑ j, p j * ⟪a.e i, y p j⟫ ^ 2
  have hf : Continuous f := continuous_finsetSum _ fun j _ =>
    (continuous_apply j).mul ((continuous_const.inner (hc j)).pow 2)
  exact integrable_posterior a.μ a.q a.hq hf.continuousOn

theorem power_eq (ha : a.p = a.q) (l : Bool) :
    a.inputPower l = ∫ w, ∑ i ∈ univ.filter (fun i => a.row i = l),
      energy a.e (a.q w) (a.X w) i ∂a.μ := by
  rw [inputPower,integral_finsetSum _ (fun i _ => a.energy_integrable i)]
  refine sum_congr rfl fun i _ => ?_
  have hi : MemLp (fun z : D => ⟪a.e i,a.X z.1.1 z.1.2⟫) 2 a.draw :=
    a.X_lp.continuousLinearMap_comp (innerSL ℝ (a.e i))
  refine (a.draw_eq hi.integrable_sq).trans ?_
  simp only [ha,integral_const,probReal_univ,one_smul,energy]

theorem private_power (ha : a.p = a.q) : a.inputPower false = a.privateCost := by
  have he : univ.filter (fun i => a.row i = false) = a.sharedᶜ := by
    ext i
    simp [shared]
  rw [a.power_eq ha,he]
  rfl

variable (μ : Measure W) [IsProbabilityMeasure μ] {L : W → Ω} {I : W → ι}

theorem Tagged.power (h : a.Tagged μ L I) (l : Bool) :
    a.inputPower l = ∑ i ∈ univ.filter (fun i => a.row i = l),
      ∫ w, ⟪a.e i,a.X (L w) (I w)⟫^2 ∂μ := by
  refine sum_congr rfl fun i _ => ?_
  have hi : MemLp (fun z : D => ⟪a.e i,a.X z.1.1 z.1.2⟫) 2 a.draw :=
    a.X_lp.continuousLinearMap_comp (innerSL ℝ (a.e i))
  erw [← (Tagged.draw a μ h).hasLaw.integral_comp hi.integrable_sq.aestronglyMeasurable]
  exact (integral_fun_fst (μ := μ) (ν := stdGaussian (Space n)) (fun w => ⟪a.e i,a.X (L w) (I w)⟫^2)).trans (by
    rw [probReal_univ,one_smul])

variable {ν : Measure ((Ω × Space l) × Space m)} [IsProbabilityMeasure ν]
    (hR : MeasurePreserving (fun z : (Ω × Space l) × Space m => z.1.1) ν a.μ)
    (p : ((Ω × Space l) × Space m) → Law ι)
    (hp : Measurable (fun z => (p z).prob))
    {X : W → Space l} {Y : W → Space m} {θ : ℝ}

set_option maxHeartbeats 600000 in
theorem extra_power (ha : a.Tagged μ L I)
    (hn : (a.refine p hR hp).Tagged (HighExtras.pair μ l m θ) (tag L X Y) (fun z => I z.1.1))
    (r : Bool) : (a.refine p hR hp).inputPower r = a.inputPower r := by
  rw [Tagged.power (a.refine p hR hp) (HighExtras.pair μ l m θ) hn r,Tagged.power a μ ha r]
  refine sum_congr rfl fun i _ => ?_
  change (∫ z : (W × Space l) × Space m, ⟪a.e i,a.X (L z.1.1) (I z.1.1)⟫^2 ∂HighExtras.pair μ l m θ) = _
  unfold HighExtras.pair
  erw [integral_fun_fst (fun z : W × Space l => ⟪a.e i,a.X (L z.1) (I z.1)⟫^2),
    integral_fun_fst (fun w => ⟪a.e i,a.X (L w) (I w)⟫^2),
    probReal_univ,probReal_univ,one_smul,one_smul]

end Six.EntranceReal.Classes
