import Six.DirectSimMean
import Six.CrossWeakScales

/-! A perturbation estimate for projected second moments. The two
perturbations may be dependent on each other and on the signal. -/

noncomputable section
namespace Six.MeanWindowHigh

open MeasureTheory ProbabilityTheory Letters.Channel Real Comparison

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {X Y A B : Ω → ℝ}

theorem sq_sum (x y z : ℝ) : (x+y-z)^2 ≤ 2*x^2+4*y^2+4*z^2 := by
  linear_combination sq_nonneg (x-y+z) + 2 * sq_nonneg (y+z)

theorem change_upper (hx : MemLp X 2 μ) (ha : MemLp A 2 μ) (hb : MemLp B 2 μ)
    (he : ∀ ω, Y ω = X ω + A ω - B ω) :
    (∫ ω, Y ω^2 ∂μ) ≤ 2*(∫ ω, X ω^2 ∂μ) + 4*(∫ ω, A ω^2 ∂μ) + 4*(∫ ω, B ω^2 ∂μ) := by
  have h₁ := hx.integrable_sq.const_mul 2
  have h₂ := ha.integrable_sq.const_mul 4
  have h₃ := hb.integrable_sq.const_mul 4
  simp_rw [he]
  rw [← integral_const_mul,← integral_const_mul,← integral_const_mul,
    ← integral_add h₁ h₂,← integral_add (h₁.fun_add h₂) h₃]
  exact integral_mono ((hx.add ha).sub hb).integrable_sq ((h₁.fun_add h₂).fun_add h₃)
    (fun ω => sq_sum (X ω) (A ω) (B ω))

theorem change_bounds (hx : MemLp X 2 μ) (hy : MemLp Y 2 μ) (ha : MemLp A 2 μ)
    (hb : MemLp B 2 μ) (he : ∀ ω, Y ω = X ω + A ω - B ω)
    {g D : ℝ} (hg : g ≤ 1/1000) (hd : 0 ≤ D)
    (hl : 1/16*D ≤ ∫ ω, X ω^2 ∂μ) (hu : (∫ ω, X ω^2 ∂μ) ≤ 24*D)
    (hp : (∫ ω, A ω^2 ∂μ) ≤ 3*g*D) (hr : (∫ ω, B ω^2 ∂μ) ≤ 3*g*D) :
    1/64*D ≤ (∫ ω, Y ω^2 ∂μ) ∧ (∫ ω, Y ω^2 ∂μ) ≤ 49*D := by
  have hf (ω : Ω) : X ω = Y ω + B ω - A ω := by rw [he]; ring
  have hm := mul_le_mul_of_nonneg_right hg hd
  constructor
  · linarith only [change_upper hy hb ha hf,hl,hp,hr,hd,hm]
  · linarith only [change_upper hx ha hb he,hu,hp,hr,hd,hm]

theorem heat_bounds (b : Heats) : 0 ≤ b.d ∧ b.d ≤ 1 ∧ 1 ≤ b.q ∧ b.q ≤ 3 := by
  have hd : 0 ≤ b.d := mul_nonneg (exp_pos _).le b.η_pos.le
  have he := mul_le_mul_of_nonneg_left b.η_le (exp_pos 1).le
  change b.d ≤ _ at he
  refine ⟨hd,?_,?_,?_⟩ <;> linarith only [he,b.qd,exp_one_lt_three,exp_one_gt_two,hd]

end Six.MeanWindowHigh
