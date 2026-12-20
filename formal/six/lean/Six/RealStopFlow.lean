import Six.RealStopRows
import Six.RealFlowRows

/-! Scale a full joint heat path, including any number of kept
coordinates. The standardized centers stay fixed and the two active
rows account for the entire change of the entropy. -/

noncomputable section
namespace Six.EntranceReal.Stop

open MeasureTheory ProbabilityTheory HeatBlocks Comparison Comparison.TwoRows Finset Real
open scoped RealInnerProductSpace

variable {κ E Ω : Type} [Fintype κ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (e : OrthonormalBasis κ ℝ E) (row : κ → Option Bool)
    (k : Constants) (v : Reference) (f : Frame) (j : Row) (b : Heats)
    {δ : ℝ} (hv : Valid v δ)

def JointCounts : Prop :=
  ∀ l, ((univ.filter (fun i => row i = some l)).card : ℝ) = length f j l

def factors := RealFlow.extend row (fun _ => 1) (factor k v b)

omit [Fintype κ] in
include hv in
theorem factors_pos : ∀ i, 0 < factors row k v b i :=
  RealFlow.extend_pos row (fun _ _ => one_pos) (factor_pos k v b hv)

theorem joint_shift (hc : JointCounts row f j) :
    (∑ i, log (factors row k v b i)) =
      entropyShift k v f j b false + entropyShift k v f j b true := by
  have he (l : Bool) : (∑ i ∈ univ.filter (fun i => row i = some l),
      log (factors row k v b i)) = entropyShift k v f j b l := by
    calc
      _ = ∑ _i ∈ univ.filter (fun i => row i = some l), log (factor k v b l) :=
        sum_congr rfl fun i hi => by simp only [factors,RealFlow.extend,(mem_filter.mp hi).2]
      _ = _ := by rw [sum_const,nsmul_eq_mul,hc l]; rfl
  have hk : (∑ i ∈ univ.filter (fun i => row i = none), log (factors row k v b i)) = 0 :=
    sum_eq_zero fun i hi => by simp [factors,RealFlow.extend,(mem_filter.mp hi).2]
  rw [← sum_fiberwise univ row,Fintype.sum_option,hk,zero_add,Fintype.sum_bool,he,he,add_comm]

variable (S₀ : κ → ℝ)

omit [Fintype κ] in
include hv in
theorem end_variance (i : κ) :
    RealFlow.extend row S₀ (fun _ => 2 * b.d) i =
      factors row k v b i * RealFlow.extend row S₀ (target k v b b.ell) i := by
  cases h : row i <;> simp [RealFlow.extend,factors,h,noise_eq k v b hv]

theorem standardize (S B : κ → ℝ) (hp : ∀ i, 0 < B i) (x : E) :
    inverseRoot e (fun i => B i * S i) (rootMap e B x) = inverseRoot e S x := by
  apply e.repr.injective
  ext i
  simp only [OrthonormalBasis.repr_apply_apply, inverseRoot, rootMap, FineRotation.diag_inner,
    sqrt_mul (hp i).le, mul_inv_rev, mul_assoc, inv_mul_cancel_left₀ (sqrt_pos.mpr (hp i)).ne']

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace Ω] (μ : Measure Ω)

omit [BorelSpace E] in
theorem flow_scale (S B : κ → ℝ) (hp : ∀ i, 0 < B i) (hs : ∀ i, 0 < S i) (X : Ω → E) :
    RealFlow.H e μ (rootMap e B ∘ X) (fun i => B i * S i) =
      RealFlow.H e μ X S + ∑ i, log (B i) := by
  have he : inverseRoot e (fun i => B i * S i) ∘ (rootMap e B ∘ X) =
      inverseRoot e S ∘ X := funext fun _ => standardize e S B hp _
  simp only [RealFlow.H, he, log_mul (hp _).ne' (hs _).ne', sum_add_distrib]
  ring

omit [BorelSpace E] in
include hv in
theorem flow_shift (β₀ : κ → ℝ) (X Q : Ω → E)
    (hk : ∀ i, row i = none → 0 < S₀ i) (hc : JointCounts row f j) :
    RealFlow.H e μ (rootMap e (factors row k v b) ∘
        RealFlow.signal row e k v b β₀ X Q b.ell)
        (RealFlow.extend row S₀ (fun _ => 2 * b.d)) =
      RealFlow.curve row e μ k v b β₀ S₀ X Q (target k v b) b.ell +
        entropyShift k v f j b false + entropyShift k v f j b true := by
  rw [funext (end_variance row k v b hv S₀),flow_scale e μ _ _
    (factors_pos row k v b hv) (RealFlow.extend_pos row hk (target_pos k v b hv)),
    joint_shift row k v f j b hc,add_assoc]
  rfl

end Six.EntranceReal.Stop
