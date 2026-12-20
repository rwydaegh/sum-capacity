import Six.RealFlowLift
import Six.RealFlowMarginal

/-! First sample the Gaussian partner over the observed label
and residual. Then realize the full replacement sample conditional
on the common observation and the new noise. -/

noncomputable section
namespace Six.EntranceReal.RealFlow

open MeasureTheory ProbabilityTheory HeatBlocks Letters.Channel Comparison Comparison.TwoRows
open scoped ProbabilityTheory

variable {ι J A B Ω Ω' : Type} [Fintype ι] [Fintype J] [MeasurableSpace A]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] {n : ℕ}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace B]
    [StandardBorelSpace Ω'] [Nonempty Ω']
    {a : Classes ι J (Space n) A} {k : Constants} {v : Reference} {b : Heats} {u : ℝ}
    (c : Classes.Plan a k v b u)
    {P : Measure Ω} [IsProbabilityMeasure P] {R : Measure Ω'} [IsProbabilityMeasure R]
    {f : Ω → (A × ι) × Space n}

local notation "W" => Space n
local notation "Ξ" => (Ω × Space n) × Ω'
local notation "π" => a.μ ⊗ₘ c.K
local notation "γ" => gaussian a.e (a.reference k v b u)

theorem realize_plan (hf : HasLaw f a.draw P) :
    ∃ ν : Measure (Ω × W), MeasurePreserving Prod.fst ν P ∧
      HasLaw (fun w => ((f w.1).1.1,a.residual k v b u (f w.1),w.2)) (π) ν := by
  let := a.prob
  let σ : A × W × W ≃ᵐ (A × W) × W := MeasurableEquiv.prodAssoc.symm
  let η := (π).map σ
  have hσ : MeasurePreserving σ (π) η := ⟨σ.measurable,rfl⟩
  have : IsProbabilityMeasure η :=
    (Measure.isProbabilityMeasure_map_iff σ.measurable.aemeasurable).mpr inferInstance
  have he : η.fst = a.μ ⊗ₘ a.experiment (a.S k v b u) := by
    rw [Measure.fst,show η = (π).map σ from rfl,Measure.map_map measurable_fst σ.measurable]
    exact c.left_law.map_eq
  have hh : HasLaw (fun z => ((f z).1.1,a.residual k v b u (f z))) η.fst P := by
    rw [he]
    exact (a.draw_residual k v b u).fun_comp hf
  obtain ⟨ν,hp,hl⟩ := extend_joint hh
  exact ⟨ν,hp,(hσ.symm σ).comp_hasLaw hl⟩

theorem realize_joint [MeasurableEq (B × W)] (hf : HasLaw f a.draw P)
    {r : A → B} (hr : Measurable r) {g : Ω' → B × W}
    (hg : MeasurePreserving g R ((a.μ.map r).prod (γ))) :
    ∃ ν : Measure (Ξ), MeasurePreserving (fun w => w.1.1) ν P ∧
      MeasurePreserving Prod.snd ν R ∧
      HasLaw (fun w => ((f w.1.1).1.1,a.residual k v b u (f w.1.1),w.1.2)) (π) ν ∧
      ∀ᵐ w ∂ν, (r (f w.1.1).1.1,w.1.2) = g w.2 := by
  let := a.prob
  obtain ⟨η,hp,hl⟩ := realize_plan c hf
  have : IsProbabilityMeasure η := hp.hasLaw.isProbabilityMeasure
  have hr' : MeasurePreserving r a.μ (a.μ.map r) := ⟨hr,rfl⟩
  have hh : HasLaw (fun z : Ω × W => (r (f z.1).1.1,z.2)) (R.map g) η := by
    rw [hg.map_eq]
    exact (hr'.prod (MeasurePreserving.id (γ))).comp_hasLaw (c.right_law.comp hl)
  obtain ⟨ν,ha,hb,he⟩ := extend_copy hg.measurable hh
  exact ⟨ν,hp.comp ha,hb,hl.comp ha.hasLaw,he⟩

end Six.EntranceReal.RealFlow
