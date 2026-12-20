import Six.RealFlowCompare
import Six.RealFlowJoint
import Six.RealFlowSamples

/-! The cost and entropy inequality on a physical coupling. The kept
coordinates agree exactly. Only the two moving blocks contribute to
the standardized displacement. -/

noncomputable section
namespace Six.EntranceReal.RealFlow

open MeasureTheory ProbabilityTheory Finset Real
open scoped RealInnerProductSpace

variable {κ Ω Ω' Ξ E : Type} [Fintype κ] [MeasurableSpace Ω] [MeasurableSpace Ω']
    [MeasurableSpace Ξ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (row : κ → Option Bool) (e : OrthonormalBasis κ ℝ E)
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ρ : Measure Ω'} [IsProbabilityMeasure ρ]
    {ν : Measure Ξ} {p : Ξ → Ω × E} {q : Ξ → Ω' × E}
    {X : Ω → E} {Y Q : Ω' → E} {S T : κ → ℝ}

local notation "γ" => stdGaussian E

/-- Conditions on an ordinary displacement before passing to L². -/
structure Transport (p : Ξ → Ω × E) (q : Ξ → Ω' × E) (ν : Measure Ξ)
    (X : Ω → E) (Y Q : Ω' → E) (S T : κ → ℝ) (B m : Bool → ℝ) (cost : ℝ) where
  D : Ξ → E
  observed : ∀ᵐ w ∂ν, output e S X (p w) = output e T Y (q w) + D w
  kept : ∀ j, row j = none → ∀ᵐ w ∂ν, ⟪e j,D w⟫ = 0
  centered : ∀ l, (∑ j ∈ univ.filter (fun j => row j = some l),
    ∫ w, ⟪e j,Q (q w).1⟫ * ⟪e j,D w⟫ ∂ν) = 0
  second : ∀ l, (∑ j ∈ univ.filter (fun j => row j = some l),
    ∫ w, (√(T j) * ⟪e j,(q w).2⟫ + ⟪e j,D w⟫)^2 ∂ν) = m l
  bound : (∑ l, (∑ j ∈ univ.filter (fun j => row j = some l),
    ∫ w, ⟪e j,D w⟫^2 ∂ν) / B l) ≤ cost

set_option maxHeartbeats 850000 in
theorem coupling (hp : HasLaw p (μ.prod γ) ν) (hq : HasLaw q (ρ.prod γ) ν)
    (hx : Measurable X) (hi : MemLp X 2 μ) (hs : ∀ j, 0 < S j)
    (hy : Measurable Y) (hj : MemLp Y 2 ρ) (ht : ∀ j, 0 < T j) (hQ : MemLp Q 2 ρ)
    {B m : Bool → ℝ} {cost : ℝ} (hb : ∀ j l, row j = some l → T j = B l)
    (c : Transport row e p q ν X Y Q S T B m cost) :
    ∃ D : Bool → Blocks κ ν,
      (∀ l, ⟪((trial e ρ hy hQ T).scores row hq l).Q,D l⟫ = 0 ∧
        ‖((trial e ρ hy hQ T).scores row hq l).Z + D l‖^2 = m l) ∧
      (∑ l, ‖D l‖^2/B l) ≤ cost ∧
      H e μ X S ≤ H e ρ Y T +
        ∑ l, (2*⟪((trial e ρ hy hQ T).scores row hq l).S,D l⟫ + ‖D l‖^2/B l) := by
  have hd : MemLp c.D 2 ν := by
    refine ((hp.memLp_comp (output_mem e S μ hi)).sub
      (hq.memLp_comp (output_mem e T ρ hj))).ae_eq ?_
    filter_upwards [c.observed] with w hw
    simp only [Pi.sub_apply,Function.comp_apply,hw,add_sub_cancel_left]
  refine ⟨shift row e hd,?_,?_,?_⟩
  · intro l
    constructor
    · exact (Family.inner_joint row (trial e ρ hy hQ T).Q (displacement e hd) hq l).trans (c.centered l)
    · exact (Family.norm_add_joint row (trial e ρ hy hQ T).Z (displacement e hd) hq l).trans (c.second l)
  · simp_rw [shift_sq]
    exact c.bound
  · have hh := H_compare e S μ T ρ hp hq hx hi hs hy hj ht hd c.observed
    rw [shift_pair row e hd T c.kept hy hq,shift_energy row e hd T c.kept ht B hb] at hh
    rw [sum_add_distrib,← mul_sum,← add_assoc]
    exact hh

end Six.EntranceReal.RealFlow
