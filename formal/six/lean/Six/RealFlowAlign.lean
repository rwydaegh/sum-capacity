import Six.RealFlowActual
import Six.RealFlowCompare
import Six.RealFlowSplit
import Six.EntranceRealPlacedMoments

/-! The two receivers share the retained output, the moving signal,
and the translation of the active residual. Only the law of this
observable pair is required, so auxiliary labels can differ. -/

noncomputable section
namespace Six.EntranceReal.RealFlow

open MeasureTheory ProbabilityTheory HeatBlocks Letters.Channel Comparison Comparison.TwoRows
  FrameLabel Finset Real
open scoped RealInnerProductSpace ProbabilityTheory

variable {ι J A κ Ω Ω' : Type} [Fintype ι] [Fintype J] [MeasurableSpace A]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] {n : ℕ}
    [Fintype κ] [DecidableEq κ] [MeasurableSpace Ω] [MeasurableSpace Ω']
    {k : Constants} {v : Reference} {b : Heats} {u : ℝ}
    {row : κ → Option Bool} {e : OrthonormalBasis κ ℝ (Space n)}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ρ : Measure Ω'} [IsProbabilityMeasure ρ]
    {X Q : Ω → Space n} {Y Q' : Ω' → Space n} {S T : κ → ℝ}
    {K : Finset κ}

local notation "E" => Space n
local notation "V" => Space (Fintype.card K)
local notation "γ" => stdGaussian (Space n)

variable {a : Classes ι J (Space (Fintype.card K)) A}
    (h : Classes.Placement a k v b u row e μ S X Q)

structure Alignment (T : κ → ℝ) (ρ : Measure Ω') (Y Q' : Ω' → E) where
  I : V →L[ℝ] E
  g : A → E
  mg : Measurable g
  mq : Measurable h.q
  reference : LowAxes.block K T = gaussian a.e (a.reference k v b u)
  active : ∀ j, h.axis j ∈ K
  insert : ∀ j z, ⟪e (h.axis j),I z⟫ = ⟪a.e j,z⟫
  kept : ∀ j, row j = none → ∀ z, ⟪e j,I z⟫ = 0
  split : ∀ z, rest e K z + I (project e K z) = z
  observed : ∀ᵐ w ∂μ.prod γ, output e S X w =
    g (h.point w).1.1 + I (a.residual k v b u (h.point w))
  law : (μ.prod γ).map (fun w => (g (h.point w).1.1,Q w.1)) =
    (ρ.prod γ).map (trialInfo e K T Y (activePart row e ∘ Q'))

namespace Alignment

variable {h} (l : Alignment (K := K) h T ρ Y Q')

omit [IsProbabilityMeasure μ] [MeasurableSingletonClass ι] in
theorem sample (hy : Measurable Y) (hq : Measurable Q') :
    MeasurePreserving (trialSample e K T Y (activePart row e ∘ Q')) (ρ.prod γ)
      ((a.μ.map (fun z => (l.g z,h.q z))).prod (gaussian a.e (a.reference k v b u))) := by
  let r (z : A) := (l.g z,h.q z)
  have hr : Measurable r := l.mg.prodMk l.mq
  have hh : HasLaw (fun w => (h.point w).1.1) a.μ (μ.prod γ) :=
    a.label_law.fun_comp h.law
  have he : a.μ.map r = (μ.prod γ).map (fun w => (l.g (h.point w).1.1,Q w.1)) := by
    refine ((hasLaw_map hr.aemeasurable).comp hh).map_eq.symm.trans (Measure.map_congr ?_)
    filter_upwards [h.known] with w hw
    exact Prod.ext rfl hw.symm
  rw [← l.reference,show (fun z => (l.g z,h.q z)) = r from rfl,he,l.law]
  exact trialSample_law e K T Y _ ρ hy ((activePart row e).continuous.measurable.comp hq)

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ρ] [MeasurableSingletonClass ι] in
theorem restore (z : Ω' × E) :
    (trialInfo e K T Y (activePart row e ∘ Q') z).1 +
      l.I (project e K (rootMap e T z.2)) = output e T Y z := by
  change Y z.1 + rest e K (rootMap e T z.2) + _ = _
  rw [add_assoc,l.split]
  rfl

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ρ] [MeasurableSingletonClass ι] in
theorem projected (l : Alignment (K := K) h T ρ Y Q') (j : J) (z : E) :
    ⟪a.e j,project e K (rootMap e T z)⟫ = √(T (h.axis j)) * ⟪e (h.axis j),z⟫ := by
  have he := congrArg (fun y => ⟪e (h.axis j),y⟫) (l.split (rootMap e T z))
  simp only [inner_add_right,rest,FineRotation.diag_inner,ite_eq_left (l.active j),
    zero_mul,zero_add,l.insert] at he
  rw [he,rootMap,FineRotation.diag_inner]

end Alignment
end Six.EntranceReal.RealFlow
