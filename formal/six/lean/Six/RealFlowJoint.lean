import Six.RealFlowAxes
import Six.RealFlowBlock

/-! A displacement on the coupling space need not be a function of
either observation alone. Compute its pairings against pulled vectors
on that space, preserving the physical units of each coordinate. -/

noncomputable section
namespace Six.EntranceReal.RealFlow

open MeasureTheory ProbabilityTheory Finset Real
open HeatBlocks (inverseRoot)
open scoped RealInnerProductSpace

variable {κ Ω Ξ E : Type} [Fintype κ] [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ : Measure Ω} {ν : Measure Ξ} (row : κ → Option Bool)

namespace Family

variable (f : Family κ μ) (g : Family κ ν) {p : Ξ → Ω} (hp : HasLaw p μ ν)

def reindex : Family κ ν where
  val j := f.val j ∘ p
  lp j := hp.memLp_comp (f.lp j)

theorem inner_joint (l : Bool) :
    ⟪f.pull row hp l,g.pull row HasLaw.id l⟫ =
      ∑ j ∈ univ.filter (fun j => row j = some l), ∫ w, f.val j (p w) * g.val j w ∂ν :=
  (f.reindex hp).inner_pull g row HasLaw.id l

theorem norm_add_joint (l : Bool) :
    ‖f.pull row hp l + g.pull row HasLaw.id l‖^2 =
      ∑ j ∈ univ.filter (fun j => row j = some l), ∫ w, (f.val j (p w) + g.val j w)^2 ∂ν := by
  have hh := ((f.reindex hp).plus g).norm_pull row HasLaw.id l
  rw [pull_plus] at hh
  exact hh

end Family

private theorem active_sum (f : κ → ℝ) (hf : ∀ j, row j = none → f j = 0) :
    (∑ j, f j) = ∑ l, ∑ j ∈ univ.filter (fun j => row j = some l), f j := by
  rw [← sum_fiberwise univ row,Fintype.sum_option,sum_eq_zero (s := univ.filter
    (fun j => row j = none)) (fun j hj => hf j (mem_filter.mp hj).2), zero_add]

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (e : OrthonormalBasis κ ℝ E)
    {D : Ξ → E} (hd : MemLp D 2 ν)

def displacement : Family κ ν where
  val j w := ⟪e j,D w⟫
  lp j := hd.continuousLinearMap_comp (innerSL ℝ (e j))

def shift (l : Bool) := (displacement e hd).pull row HasLaw.id l

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem shift_sq (l : Bool) :
    ‖shift row e hd l‖^2 =
      ∑ j ∈ univ.filter (fun j => row j = some l), ∫ w, ⟪e j,D w⟫^2 ∂ν :=
  (displacement e hd).norm_pull row HasLaw.id l

variable (T : κ → ℝ) (hzero : ∀ j, row j = none → ∀ᵐ w ∂ν, ⟪e j,D w⟫ = 0)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
include hzero in
theorem shift_energy (ht : ∀ j, 0 < T j) (B : Bool → ℝ)
    (hb : ∀ j l, row j = some l → T j = B l) :
    (∫ w, ‖inverseRoot e T (D w)‖^2 ∂ν) = ∑ l, ‖shift row e hd l‖^2 / B l := by
  have he (w : Ξ) : ‖inverseRoot e T (D w)‖^2 = ∑ j, ⟪e j,D w⟫^2 / T j := by
    rw [← e.sum_sq_inner_right]
    refine sum_congr rfl fun j _ => ?_
    rw [inverseRoot,FineRotation.diag_inner,mul_pow,inv_pow,sq_sqrt (ht j).le,div_eq_inv_mul]
  have hi (j : κ) : Integrable (fun w => ⟪e j,D w⟫^2 / T j) ν :=
    ((displacement e hd).lp j).integrable_sq.div_const _
  simp_rw [he]
  rw [integral_finsetSum _ (fun j _ => hi j),active_sum row]
  · refine sum_congr rfl fun l _ => ?_
    rw [shift_sq,sum_div]
    exact sum_congr rfl fun j hj => by rw [integral_div,hb j l (mem_filter.mp hj).2]
  · intro j hj
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hzero j hj] with w hw
    simp [hw]

local notation "γ" => stdGaussian E

variable [IsProbabilityMeasure μ] {X : Ω → E} (hX : Measurable X)
    {q : Ξ → Ω × E}

def outputScore : Family κ (μ.prod γ) :=
  ⟨component e μ X T,component_lp e μ hX T⟩

include hzero in
set_option maxHeartbeats 850000 in
theorem shift_pair (hq : HasLaw q (μ.prod (stdGaussian E)) ν) :
    (∫ w, ⟪Mixture.score (μ.map (inverseRoot e T ∘ X))
        ((inverseRoot e T ∘ X) (q w).1+(q w).2), inverseRoot e T (D w)⟫ ∂ν) =
      ∑ l, ⟪(outputScore e T hX).pull row hq l,shift row e hd l⟫ := by
  have he (w : Ξ) :
      ⟪Mixture.score (μ.map (inverseRoot e T ∘ X))
        ((inverseRoot e T ∘ X) (q w).1+(q w).2), inverseRoot e T (D w)⟫ =
      ∑ j, component e μ X T j (q w) * ⟪e j,D w⟫ := by
    rw [← e.sum_inner_mul_inner]
    refine sum_congr rfl fun j _ => ?_
    rw [inverseRoot,FineRotation.diag_inner,real_inner_comm (e j) (Mixture.score _ _)]
    simp only [component,inverseRoot,Function.comp_apply]
    ring
  have hi (j : κ) : Integrable (fun w => component e μ X T j (q w) * ⟪e j,D w⟫) ν :=
    (hq.memLp_comp (component_lp e μ hX T j)).integrable_mul ((displacement e hd).lp j)
  simp_rw [he]
  rw [integral_finsetSum _ (fun j _ => hi j),active_sum row]
  · refine sum_congr rfl fun l _ => ?_
    exact ((outputScore e T hX).inner_joint row (displacement e hd) hq l).symm
  · intro j hj
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hzero j hj] with w hw
    simp [hw]

end Six.EntranceReal.RealFlow
