import Six.OutputErrorTotal
import Six.OutputErrorInputs

/-! # The clean pilot score after disclosure

Compare the score at unit heat to the loss on the interval starting
at the later pilot. The increase of that loss is bounded by the
conditional information in the fresh reading of the class mean.
-/

noncomputable section
namespace Six.OutputError

open Real Comparison Letters.Channel MeasureTheory FineInformation PilotCharge Set

theorem segment {a b k : ℝ} {D : ℝ → ℝ} (hab : a ≤ b)
    (h : ∀ t ∈ Icc a b, ∃ d, HasDerivAt D d t ∧ d ≤ k) :
    D b - D a ≤ k*(b-a) := by
  have hd (t) (ht : t ∈ Icc a b) : DifferentiableAt ℝ D t ∧ deriv D t ≤ k := by
    obtain ⟨_,hu,hv⟩ := h t ht
    exact ⟨hu.differentiableAt, hu.deriv.trans_le hv⟩
  exact (convex_Icc a b).image_sub_le_mul_sub_of_deriv_le
    (fun t ht => (hd t ht).1.continuousAt.continuousWithinAt)
    (fun t ht => (hd t (interior_subset ht)).1.differentiableWithinAt)
    (fun t ht => (hd t (interior_subset ht)).2)
    a (left_mem_Icc.mpr hab) b (right_mem_Icc.mpr hab) hab

def scoreRate (τ ξ ρ : ℝ) := (1 + predictK ξ * (1+ρ))/(1-τ)

theorem scoreRate_nonneg {τ ξ ρ : ℝ} (hτ : τ < 1) (hξ : 0 < ξ) (hρ : 0 ≤ ρ) :
    0 ≤ scoreRate τ ξ ρ := by
  have hp := predictK_pos hξ
  have hd := sub_pos.mpr hτ
  unfold scoreRate
  positivity

variable {n : ℕ} (x : Word n) (k : Constants) (F : Design x) (s : Labels x k F)
    {v : Reference} {i j : Row} (h : PilotCharge.Record x k F s v i j)

local notation "ν" => terminalLaw x k F s h (1-k.θ)

def addedCost (w : ℝ) := ∫ y, 2*(sideInfo x k F s h w y).toReal ∂ν

theorem pilot_score {ξ τ J : ℝ} (hg : 0 < v.g) (hθ : 0 < k.θ)
    (hτ : τ < 1) (hξ : 0 < ξ) (hξ' : ξ < 1) (hx : v.g*v.r ≤ 1)
    (hJ : i.J = bU x k F s 1 - bU x k F s (1+ξ))
    (hD : i.D₁ = ∫ y, deviation x k F s 1 y ∂law x k F)
    (hres : i.D₁ ≤ k.res * Comparison.residual v i j)
    (loss fisher : ℝ → ℝ)
    (hheat : ∀ t ∈ Icc τ 1, HasDerivAt loss (-fisher t) t)
    (hmono : AntitoneOn fisher (Icc τ 1))
    (hkeep : J ≤ fisher 1)
    (hchain : loss τ - loss 1 ≤ i.R + addedCost x k F s h (1+ξ/4)) :
    J ≤ scoreRate τ ξ k.res * M v i j := by
  have hm := segment (D := loss) (k := -J) hτ.le fun t ht =>
    ⟨_,hheat t ht,neg_le_neg (hkeep.trans (hmono ht (right_mem_Icc.mpr hτ.le) ht.2))⟩
  have hc := side_total x k F s h hθ hξ hξ' hx (by positivity : 0 < 1+ξ/4) hJ hD
  have ha := integral_nonneg (μ := ν) (fun y =>
    show 0 ≤ (sideInfo x k F s h (1+ξ/4) y).toReal from ENNReal.toReal_nonneg)
  unfold addedCost at hchain
  rw [integral_const_mul] at hc hchain
  have h₁ := (M_bounds (i := i) (j := j) hg).2.1
  have h₂ : i.J ≤ M v i j := by
    unfold M
    linarith only [residual_nonneg v i j hg,i.hR]
  have h₃ : Comparison.residual v i j ≤ M v i j := by
    unfold M
    linarith only [i.hJ,i.hR]
  have h₄ := mul_le_mul_of_nonneg_left (add_le_add h₂
    (hres.trans (mul_le_mul_of_nonneg_left h₃ k.res_nonneg))) (predictK_pos hξ).le
  rw [scoreRate,div_mul_eq_mul_div,le_div_iff₀ (sub_pos.mpr hτ)]
  linarith only [hm,hchain,hc,h₁,h₄,mul_nonneg hξ.le ha]

end Six.OutputError
