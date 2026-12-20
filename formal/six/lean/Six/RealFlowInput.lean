import Six.RealFlowRows
import Six.RealFlowSamples

/-! Lift the physical observations to any coupling with the prescribed
marginals. The coordinate energies in the two derivative formulas are
then the squared norms of the actual block scores. -/

noncomputable section
namespace Six.EntranceReal.RealFlow

open MeasureTheory ProbabilityTheory Finset Comparison Comparison.TwoRows
open scoped RealInnerProductSpace

variable {κ Ω Ξ E : Type} [Fintype κ] [MeasurableSpace Ω] [MeasurableSpace Ξ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure Ω} [IsProbabilityMeasure μ]

structure Input (E : Type) [NormedAddCommGroup E] [MeasurableSpace E] (μ : Measure Ω) where
  X : Ω → E
  Q : Ω → E
  mx : Measurable X
  mq : Measurable Q
  ix : MemLp X 2 μ
  iq : MemLp Q 2 μ

namespace Input

variable (x : Input E μ) (row : κ → Option Bool) (e : OrthonormalBasis κ ℝ E)
    (k : Constants) (v : Reference) (b : Heats) (β₀ S₀ : κ → ℝ)
    (T : ℝ → Bool → ℝ) (u : ℝ) {ν : Measure Ξ} {p : Ξ → Ω × E}

local notation "γ" => stdGaussian E

abbrev centers := signal row e k v b β₀ x.X x.Q u

omit [IsProbabilityMeasure μ] in
theorem measurable : Measurable (x.centers row e k v b β₀ u) :=
  x.mx.add ((FineRotation.diag e _).continuous.measurable.comp x.mq)

omit [IsProbabilityMeasure μ] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem lp : MemLp (x.centers row e k v b β₀ u) 2 μ :=
  x.ix.add (x.iq.continuousLinearMap_comp (FineRotation.diag e _))

def entropyCurve := curve row e μ k v b β₀ S₀ x.X x.Q T

def sample (F Z : Family κ (μ.prod γ)) :=
  observed e μ (x.measurable row e k v b β₀ u) x.iq (extend row S₀ (T u)) F Z

def replacement :=
  trial e μ (x.measurable row e k v b β₀ u) x.iq (extend row S₀ (target k v b u))

theorem matches_sample (F Z : Family κ (μ.prod γ)) (hp : HasLaw p (μ.prod γ) ν) :
    Matches row e μ k v b β₀ S₀ x.X x.Q T u
      ((x.sample row e k v b β₀ S₀ T u F Z).scores row hp) := by
  let y := x.sample row e k v b β₀ S₀ T u F Z
  exact ⟨fun l => y.S.norm_pull row hp l,fun l => y.S.inner_pull y.Q row hp l⟩

theorem matches_replacement (hp : HasLaw p (μ.prod γ) ν) :
    Matches row e μ k v b β₀ S₀ x.X x.Q (target k v b) u
      ((x.replacement row e k v b β₀ S₀ u).scores row hp) := by
  let y := x.replacement row e k v b β₀ S₀ u
  exact ⟨fun l => y.S.norm_pull row hp l,fun l => y.S.inner_pull y.Q row hp l⟩

def Power (f : Frame) (j : Row) : Prop :=
  ∀ l, (∑ i ∈ univ.filter (fun i => row i = some l), ∫ w, ⟪e i,x.Q w⟫^2 ∂μ) =
    signalExcess v j l + length f j l * (base v l - TwoRows.noise k v l)

omit [BorelSpace E] [IsProbabilityMeasure μ] in
theorem power_prod (f : Frame) (j : Row) (h : x.Power row e k v f j) (l : Bool) :
    (∑ i ∈ univ.filter (fun i => row i = some l), ∫ w : Ω × E, ⟪e i,x.Q w.1⟫^2 ∂μ.prod γ) =
      signalExcess v j l + length f j l * (base v l - TwoRows.noise k v l) := by
  refine Eq.trans ?_ (h l)
  refine sum_congr rfl fun i _ => ?_
  have hi : MemLp (fun w => ⟪e i,x.Q w⟫) 2 μ := x.iq.continuousLinearMap_comp (innerSL ℝ (e i))
  exact measurePreserving_fst.hasLaw.integral_comp hi.integrable_sq.aestronglyMeasurable

end Input
end Six.EntranceReal.RealFlow
