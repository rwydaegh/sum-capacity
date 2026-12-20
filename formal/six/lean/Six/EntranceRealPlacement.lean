import Six.EntranceRealDraw
import Six.EntranceRealDensity
import Six.RealFlowBlock

/-! Insert the active part of the receiver in the full observation,
whose other coordinates are retained along the path. Conditional
scores use the law of the actual symbol and Gaussian draw. -/

noncomputable section
namespace Six.EntranceReal

open MeasureTheory ProbabilityTheory HeatBlocks Letters Letters.Channel
  Comparison Comparison.TwoRows Finset Real RealFlow
open scoped RealInnerProductSpace

section

variable {E W : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace W]
    (P : Measure E) [IsProbabilityMeasure P] {μ : Measure W} [IsProbabilityMeasure μ]

theorem test_lp {Y : W → E} (hY : MemLp Y 2 μ) :
    MemLp (fun w => Mixture.score P (Y w)) 2 μ := by
  refine (((memLp_const (-log (Mixture.density P 0)+1)).add hY.norm).const_mul 2).mono'
    ((Mixture.score_measurable P).comp_aemeasurable
      hY.aestronglyMeasurable.aemeasurable).aestronglyMeasurable ?_
  exact ae_of_all _ fun w => RealFlow.score_bound P (Y w)

end

namespace Classes

variable {ι κ κ' Ω W E : Type} [Fintype ι] [Fintype κ] [Fintype κ']
    [MeasurableSpace Ω] {n : ℕ} (a : Classes ι κ (Space n) Ω)
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace W]
    (k : Constants) (v : Reference) (b : Heats) (u : ℝ)
    (row : κ' → Option Bool) (e : OrthonormalBasis κ' ℝ E)
    (μ : Measure W) (S : κ' → ℝ) (X Q : W → E)

local notation "γ" => stdGaussian E
local notation "D" => (Ω × ι) × Space n

/-- On the full receiver draw, the moving signal is known given the
label, and the standardized output is an affine function of the residual
with a label-dependent translation. -/
structure Placement where
  axis : κ ↪ κ'
  active : ∀ l, univ.filter (fun j => row j = some l) =
    (univ.filter (fun j => a.row j = l)).map axis
  point : W × E → D
  law : HasLaw point a.draw (μ.prod γ)
  c : Ω → E
  hc : MemLp c 2 a.μ
  q : Ω → E
  hq : MemLp q 2 a.μ
  A : Space n →L[ℝ] E
  output : ∀ᵐ w ∂μ.prod γ, inverseRoot e S (X w.1) + w.2 =
    c (point w).1.1 + A (a.residual k v b u (point w))
  noise : ∀ j, ∀ᵐ w ∂μ.prod γ,
    (√(S (axis j)))⁻¹ * ⟪e (axis j),w.2⟫ =
      (√(a.S k v b u j))⁻¹ * ⟪a.e j,(point w).2⟫
  known : ∀ᵐ w ∂μ.prod γ, Q w.1 = q (point w).1.1

namespace Placement
omit [BorelSpace E]

variable {a k v b u row e μ S X Q} (h : Placement a k v b u row e μ S X Q)

def lift (f : κ → D → ℝ) (hi : ∀ i, MemLp (f i) 2 a.draw) : Family κ' (μ.prod γ) where
  val := Function.extend h.axis (fun i => f i ∘ h.point) (fun _ _ => 0)
  lp j := by
    by_cases hj : ∃ i, h.axis i = j
    · obtain ⟨i,rfl⟩ := hj
      rw [h.axis.injective.extend_apply]
      exact h.law.memLp_comp (hi i)
    · rw [Function.extend_apply' _ _ _ hj]
      exact MemLp.zero'

def F := h.lift (a.coordinate k v b u) (a.coordinate_lp k v b u)

def Z := h.lift (fun j z => ⟪a.e j,a.residual k v b u z⟫)
  (fun j => (a.residual_lp k v b u).continuousLinearMap_comp (innerSL ℝ (a.e j)))

theorem F_val (j : κ) (w : W × E) :
    h.F.val (h.axis j) w = a.coordinate k v b u j (h.point w) := by
  simp only [F,lift,h.axis.injective.extend_apply,Function.comp_apply]

theorem Z_val (j : κ) (w : W × E) :
    h.Z.val (h.axis j) w = ⟪a.e j,a.residual k v b u (h.point w)⟫ := by
  simp only [Z,lift,h.axis.injective.extend_apply,Function.comp_apply]

omit [MeasurableSingletonClass ι] in
theorem sum (l : Bool) (f : κ' → ℝ) :
    (∑ j ∈ univ.filter (fun j => row j = some l), f j) =
      ∑ i ∈ univ.filter (fun i => a.row i = l), f (h.axis i) := by
  rw [h.active,sum_map]

end Placement
end Classes
end Six.EntranceReal
