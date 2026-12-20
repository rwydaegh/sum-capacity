import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Shift information at fixed side information (Section 6.3)

The probabilistic inputs are the score bound for the derivative and a local
quadratic upper bound from disclosing the mixture component. No derivative
at zero is needed. The central and tail errors can have different sizes.
-/

namespace Letters.Shift

open Set Filter Topology

/-- Apply the scalar variational bound along the posterior mean vector.
Here m is its squared norm and v is the sub-Gaussian variance proxy. -/
theorem optimize_test {m v D : ℝ} (hv : 0 < v)
    (test : ∀ t : ℝ, t * m - v * t ^ 2 * m / 2 ≤ D) :
    m ≤ 2 * v * D := by
  have h := test (1 / v)
  field_simp at h
  linarith

/-- Young's inequality with the scale chosen to cancel the quotient term. -/
theorem young {b I J e : ℝ} (hb : 0 < b) (hi : 0 ≤ I)
    (hj : 0 ≤ J) (he : 0 ≤ e) :
    √(2 * J * (1 + e) * I) ≤ I / b + b * J * (1 + e) / 2 := by
  apply (Real.sqrt_le_iff).2
  refine ⟨by positivity, ?_⟩
  have h := sq_nonneg (I / b - b * J * (1 + e) / 2)
  field_simp at h ⊢
  linarith

/-- A quadratic upper bound in a right neighborhood gives the zero boundary
value of the information quotient. -/
theorem quotient_limit {I : ℝ → ℝ} {M : ℝ}
    (quad : ∀ᶠ b in 𝓝[>] (0 : ℝ), 0 ≤ I b ∧ I b ≤ M * b ^ 2) :
    Tendsto (fun b => I b / b) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have lim : Tendsto (fun b : ℝ => M * b) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have t : Tendsto (fun b : ℝ => b) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using t.const_mul M
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim ?_ ?_
  · filter_upwards [quad, self_mem_nhdsWithin] with b h hb
    exact div_nonneg h.1 (le_of_lt (show 0 < b from hb))
  · filter_upwards [quad, self_mem_nhdsWithin] with b h hb
    apply (div_le_iff₀ (show 0 < b from hb)).2
    simpa [pow_two, mul_assoc] using h.2

/-- Subtract the linear comparison function from the quotient. -/
theorem quotient_comparison {I : ℝ → ℝ} {C : ℝ}
    (lim : Tendsto (fun b => I b / b) (𝓝[>] (0 : ℝ)) (𝓝 0))
    (diff : ∀ b ∈ Ioc (0 : ℝ) 1, DifferentiableAt ℝ I b)
    (bound : ∀ b ∈ Ioo (0 : ℝ) 1, deriv I b ≤ I b / b + b * C)
    {a : ℝ} (ha : a ∈ Ioc (0 : ℝ) 1) : I a ≤ C * a ^ 2 := by
  let f := fun b => I b / b - C * b
  have df (b : ℝ) (hb : b ∈ Ioc (0 : ℝ) 1) :
      HasDerivAt f ((deriv I b * b - I b * 1) / b ^ 2 - C * 1) b :=
    ((diff b hb).hasDerivAt.fun_div (hasDerivAt_id' b) hb.1.ne').sub
      ((hasDerivAt_id' b).const_mul C)
  have anti : AntitoneOn f (Ioc (0 : ℝ) 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioc _ _)
    · exact fun b hb => (df b hb).continuousAt.continuousWithinAt
    · exact fun b hb => (df b (interior_subset hb)).differentiableAt.differentiableWithinAt
    · intro b hb
      rw [(df b (interior_subset hb)).deriv]
      rw [interior_Ioc] at hb
      have hp := hb.1
      have h := bound b hb
      field_simp at h ⊢
      linarith
  have limf : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have t : Tendsto (fun b : ℝ => b) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa [f] using lim.sub (t.const_mul C)
  have h : f a ≤ 0 := by
    apply ge_of_tendsto limf
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ha.1)]
      with b hb hba
    exact anti ⟨hb, (show b < a from hba).le.trans ha.2⟩ ha (show b < a from hba).le
  simpa [pow_two, mul_assoc] using (div_le_iff₀ ha.1).mp (sub_nonpos.mp h)

/-- Information for the clipped shift, in doubled units. It suffices that
the central error plus twice the tail error fits in the target budget δ
(in the paper, K⁻³). -/
theorem information_bound {I : ℝ → ℝ} {M J e r δ : ℝ}
    (hj : 0 ≤ J) (he : 0 ≤ e) (budget : e + 2 * r ≤ δ)
    (hi : ∀ b ∈ Ioo (0 : ℝ) 1, 0 ≤ I b)
    (quad : ∀ᶠ b in 𝓝[>] (0 : ℝ), I b ≤ M * b ^ 2)
    (diff : ∀ b ∈ Ioc (0 : ℝ) 1, DifferentiableAt ℝ I b)
    (score : ∀ b ∈ Ioo (0 : ℝ) 1,
      deriv I b ≤ √(2 * J * (1 + e) * I b) + b * J * r) :
    2 * I 1 ≤ (1 + δ) * J := by
  have lim : Tendsto (fun b => I b / b) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    apply quotient_limit (M := M)
    filter_upwards [quad, self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (zero_lt_one : (0 : ℝ) < 1))] with b h hb hb'
    exact ⟨hi b ⟨hb, hb'⟩, h⟩
  have comp : I 1 ≤ (J * ((1 + e) / 2 + r)) * 1 ^ 2 := by
    apply quotient_comparison lim diff _ (right_mem_Ioc.mpr zero_lt_one)
    intro b hb
    linarith only [score b hb, young hb.1 (hi b hb) hj he]
  linarith only [comp, mul_le_mul_of_nonneg_left budget hj]

end Letters.Shift
