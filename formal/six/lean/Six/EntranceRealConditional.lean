import Six.EntranceRealRows
import Six.HeatBlocksLaw
import Six.EntranceRealSquare

/-! Conditional residual score pairings at one observation time.
The output score may depend on the pilot through both the side
observation and the translation. No mean condition is imposed after
disclosing that observation. -/

noncomputable section
namespace Six.EntranceReal

open MeasureTheory ProbabilityTheory HeatBlocks FineDiagonal Letters Letters.Entropy
  Comparison Comparison.TwoRows Finset Real
open scoped RealInnerProductSpace

variable {ι κ E : Type} [Fintype ι] [Fintype κ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (e : OrthonormalBasis κ ℝ E) (p : Law ι) (V : ι → E) (S : κ → ℝ) (j : κ)

local notation "γ" => stdGaussian E

omit [Fintype ι] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem reconstruct (hs : ∀ i, 0 < S i) (i : ι) (z : E) :
    rootMap e S (centers e V S i + z) = V i + rootMap e S z := by
  rw [map_add]
  exact congrArg (· + rootMap e S z) (rootMap_inv e S hs (V i))

theorem conditional_axis (hs : ∀ i, 0 < S i) (G : E → E)
    (hi : ∀ i, MemLp (fun z => G (V i + rootMap e S z)) 2 γ) :
    (∑ i, p.prob i * ∫ z,
      component e p V S j i z * ⟪e j,G (V i + rootMap e S z)⟫ ∂γ) =
      ∑ i, p.prob i * ∫ z,
        ((√(S j))⁻¹ * ⟪e j,z⟫) * ⟪e j,G (V i + rootMap e S z)⟫ ∂γ := by
  have hh := test_axis e p (centers e V S) j (fun y => G (rootMap e S y))
    (fun i => by simp_rw [reconstruct e V S hs]; exact hi i)
  simp_rw [reconstruct e V S hs] at hh
  simp only [component,mul_assoc,integral_const_mul,
    mul_left_comm (p.prob _) (√(S j))⁻¹,← mul_sum,hh]

theorem conditional_center (q : ℝ) :
    (∑ i, p.prob i * ∫ z, component e p V S j i z * q ∂γ) = 0 := by
  have hh := test_axis e p (centers e V S) j (fun _ => q • e j) (fun _ => memLp_const _)
  simp only [real_inner_smul_right,real_inner_self_eq_norm_sq,e.norm_eq_one,one_pow,mul_one,
    integral_mul_const,noise_mean,zero_mul,mul_zero,sum_const_zero] at hh
  simp only [component,mul_assoc,integral_const_mul,integral_mul_const,
    mul_left_comm (p.prob _) (√(S j))⁻¹,← mul_sum,hh,mul_zero]

theorem conditional_response (hs : ∀ i, 0 < S i) :
    (∑ i, p.prob i * ∫ z,
      component e p V S j i z * ⟪e j,V i + rootMap e S z⟫ ∂γ) = 1 := by
  have he (i : ι) (z : E) : component e p V S j i z * ⟪e j,V i + rootMap e S z⟫ =
      axis e p (centers e V S) j i z * ⟪e j,centers e V S i + z⟫ := by
    rw [← reconstruct e V S hs,rootMap,FineRotation.diag_inner,component]
    have hp := sqrt_pos.mpr (hs j)
    field_simp
  simp_rw [he]
  exact axis_observation _ _ _ _

namespace Classes

variable {Ω : Type} [MeasurableSpace Ω] (a : Classes ι κ E Ω)
    (k : Constants) (v : Reference) (b : Heats) (u : ℝ)

def pair (l : Bool) (G : Ω → κ → ι → E → ℝ) :=
  ∑ j ∈ univ.filter (fun j => a.row j = l), ∫ w,
    ∑ i, (a.p w).prob i * ∫ z, G w j i z ∂γ ∂a.μ

def F (w : Ω) (j : κ) :=
  component a.e (a.p w) (a.X w) (a.S k v b u) j

def Z (w : Ω) (i : ι) (z : E) :=
  a.X w i + rootMap a.e (a.S k v b u) z

theorem pair_test (hs : ∀ j, 0 < a.S k v b u j) (l : Bool) (G : Ω → E → E)
    (hi : ∀ᵐ w ∂a.μ, ∀ i, MemLp (fun z => G w (a.Z k v b u w i z)) 2 γ) :
    a.pair l (fun w j i z =>
      a.F k v b u w j i z * ⟪a.e j,G w (a.Z k v b u w i z)⟫) =
    a.pair l (fun w j i z => ((√(a.S k v b u j))⁻¹ * ⟪a.e j,z⟫) *
      ⟪a.e j,G w (a.Z k v b u w i z)⟫) := by
  refine sum_congr rfl fun j _ => integral_congr_ae ?_
  filter_upwards [hi] with w hw
  exact conditional_axis _ _ _ _ _ hs _ hw

theorem pair_center (l : Bool) (q : Ω → κ → ℝ) :
    a.pair l (fun w j i z => a.F k v b u w j i z * q w j) = 0 := by
  simp only [pair,F,conditional_center,integral_zero,sum_const_zero]

theorem pair_response (hs : ∀ j, 0 < a.S k v b u j) (l : Bool) :
    a.pair l (fun w j i z => a.F k v b u w j i z * ⟪a.e j,a.Z k v b u w i z⟫) =
      (univ.filter (fun j => a.row j = l)).card := by
  let := a.prob
  simp only [pair,F,Z,conditional_response _ _ _ _ _ hs,integral_const,
    probReal_univ,one_smul,sum_const,nsmul_eq_mul,mul_one]

omit [BorelSpace E] in
theorem pair_relative (l : Bool) :
    a.pair l (fun w j i z => (a.F k v b u w j i z -
      (target k v b u l)⁻¹ * ⟪a.e j,a.Z k v b u w i z⟫)^2) =
      a.score k v b u l := by
  refine sum_congr rfl fun j hj => ?_
  have he : a.Q v j + a.S k v b u j = target k v b u l := by
    unfold Q S
    rw [(mem_filter.mp hj).2,target_eq]
  rw [← he]
  rfl

end Classes
end Six.EntranceReal
