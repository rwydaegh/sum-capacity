import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Pointwise algebra for the short-letter converse. All errors are in the units
of the corresponding input estimate, before division by Q. -/
noncomputable section
namespace Letters.Price

def L (g : ℝ) := -Real.log g
def A (g : ℝ) := g⁻¹ - 1
def m₀ (g : ℝ) := A g / g
def α (g : ℝ) := (g⁻¹ - g) / (8 * L g)
def C (g : ℝ) := A g / 4 + α g * m₀ g * (1 + L g)
def m (g η : ℝ) := m₀ g / (1 + η)
def γ (g η : ℝ) := -(m g η * (1 + L g)) / (2 * L g)
def F (g η Q S T D : ℝ) :=
  S + T + (γ g η * (T - S) + m g η * (D - S)) / Q

variable {g η Q S T D : ℝ}

theorem L_pos (hg : 0 < g) (hg1 : g < 1) : 0 < L g :=
  neg_pos.mpr (Real.log_neg hg hg1)

theorem A_pos (hg : 0 < g) (hg1 : g < 1) : 0 < A g :=
  sub_pos.mpr ((one_lt_inv₀ hg).mpr hg1)

theorem m₀_pos (hg : 0 < g) (hg1 : g < 1) : 0 < m₀ g :=
  div_pos (A_pos hg hg1) hg

theorem α_pos (hg : 0 < g) (hg1 : g < 1) : 0 < α g :=
  div_pos (sub_pos.mpr (hg1.trans ((one_lt_inv₀ hg).mpr hg1)))
    (mul_pos (by norm_num) (L_pos hg hg1))

theorem C_pos (hg : 0 < g) (hg1 : g < 1) : 0 < C g :=
  add_pos (div_pos (A_pos hg hg1) (by norm_num))
    (mul_pos (mul_pos (α_pos hg hg1) (m₀_pos hg hg1)) (add_pos one_pos (L_pos hg hg1)))

theorem m_pos (hg : 0 < g) (hg1 : g < 1) (hη : 0 ≤ η) : 0 < m g η :=
  div_pos (m₀_pos hg hg1) (by positivity)

theorem γ_neg (hg : 0 < g) (hg1 : g < 1) (hη : 0 ≤ η) : γ g η < 0 :=
  div_neg_of_neg_of_pos (neg_neg_of_pos
    (mul_pos (m_pos hg hg1 hη) (add_pos one_pos (L_pos hg hg1))))
    (mul_pos (by norm_num) (L_pos hg hg1))

theorem weights_pos (hg : 0 < g) (hg1 : g < 1) (hη : 0 ≤ η)
    (hQ : |γ g η| + m g η < Q) :
    0 < 1 - (γ g η + m g η) / Q ∧ 0 < 1 + γ g η / Q ∧ 0 < m g η / Q := by
  have hm := m_pos hg hg1 hη
  have hq := lt_trans (add_pos_of_nonneg_of_pos (abs_nonneg _) hm) hQ
  refine ⟨sub_pos.mpr ((div_lt_iff₀ hq).mpr ?_), ?_, div_pos hm hq⟩
  · linarith [le_abs_self (γ g η)]
  · have h : -1 < γ g η / Q := (lt_div_iff₀ hq).mpr (by linarith [neg_le_abs (γ g η)])
    linarith

theorem weights_sum (g η Q : ℝ) :
    (1 - (γ g η + m g η) / Q) + (1 + γ g η / Q) + m g η / Q = 2 := by ring

theorem F_eq (g η Q S T D : ℝ) :
    F g η Q S T D = (1 - (γ g η + m g η) / Q) * S +
      (1 + γ g η / Q) * T + m g η / Q * D := by
  unfold F
  ring

/-- The extra logarithm pays for an error proportional to the active rank.
At rank zero the estimate only requires nonnegative Fisher cost. -/
theorem log_tangent {β ℓ : ℝ} (hg : 0 < g) (hη : 0 ≤ η)
    (hβ : 0 ≤ β) (hℓ : 0 ≤ ℓ) (hactive : 0 < β → 0 < ℓ) :
    β * Real.log (g ^ 2 * ℓ / β) ≤
      g * (1 + η) * ℓ - β * (1 + L g + Real.log (1 + η)) := by
  rcases hβ.eq_or_lt with h | hb
  · subst β
    simp only [zero_mul, sub_zero]
    positivity
  have hl := hactive hb
  have he : 0 < 1 + η := by positivity
  have hx : 0 < g * (1 + η) * ℓ / β := by positivity
  have heq : g ^ 2 * ℓ / β = (g * (1 + η) * ℓ / β) * g / (1 + η) := by
    field_simp
  rw [heq, Real.log_div (mul_pos hx hg).ne' he.ne', Real.log_mul hx.ne' hg.ne']
  have ht := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hx) hb.le
  rw [mul_sub, mul_div_cancel₀ _ hb.ne'] at ht
  unfold L
  linarith


/-- Absorb the rank-dependent remainder r, retaining the remaining error εc. -/
theorem common_bound {β ℓ₁ ℓ₂ δ r εc : ℝ} (hg : 0 < g) (hη : 0 ≤ η)
    (hβ : 0 ≤ β) (hℓ : 0 ≤ ℓ₂) (hactive : 0 < β → 0 < ℓ₂)
    (hr : r ≤ β * Real.log (1 + η))
    (hD : D - S ≤ g * (1 + η) * ℓ₁ + β * Real.log (g ^ 2 * ℓ₂ / β) - g * δ + r + εc) :
    D - S ≤ g * (1 + η) * (ℓ₁ + ℓ₂) - (1 + L g) * β - g * δ + εc := by
  linear_combination hD + log_tangent hg hη hβ hℓ hactive + hr

theorem fisher_cancel (hg : 0 < g) (hη : 0 ≤ η) :
    m g η * g * (1 + η) = A g := by
  unfold m m₀
  field_simp

theorem rank_cancel (hg : 0 < g) (hg1 : g < 1) (η : ℝ) :
    2 * L g * γ g η + m g η * (1 + L g) = 0 := by
  unfold γ
  rw [mul_div_cancel₀ _ (mul_pos (by norm_num : (0 : ℝ) < 2) (L_pos hg hg1)).ne']
  ring

theorem constant_term (hg : 0 < g) (hg1 : g < 1) (hη : 0 ≤ η) :
    γ g η * (g⁻¹ - g) - m g η * g = -(4 * C g / (1 + η)) := by
  have hL := L_pos hg hg1
  have he : 0 < 1 + η := by positivity
  unfold γ m C α m₀
  field_simp
  ring

/-- Apply the three estimates in their useful directions. The negative price γ
requires only a lower bound for T - S. -/
theorem certificate {Λ e₁ e₂ Δ ℓ₁ ℓ₂ β δ εp εt εc : ℝ}
    (hg : 0 < g) (hg1 : g < 1) (hη : 0 ≤ η) (hQ : 0 < Q)
    (he₁ : 0 ≤ e₁) (he₂ : 0 ≤ e₂)
    (haff : S + T = Λ - e₁ - e₂ - Δ)
    (hcost : A g * (ℓ₁ + ℓ₂) - εp ≤ Q * Δ)
    (htexp : (g⁻¹ - g) * δ - 2 * L g * β - εt ≤ T - S)
    (hcommon : D - S ≤ g * (1 + η) * (ℓ₁ + ℓ₂) - (1 + L g) * β - g * δ + εc) :
    Q * (F g η Q S T D - Λ) ≤
      -(4 * C g / (1 + η)) * δ + (εp - γ g η * εt + m g η * εc) := by
  have ht := mul_le_mul_of_nonpos_left htexp (γ_neg hg hg1 hη).le
  have hd := mul_le_mul_of_nonneg_left hcommon (m_pos hg hg1 hη).le
  unfold F
  rw [haff, mul_sub, mul_add, mul_div_cancel₀ _ hQ.ne']
  linear_combination hcost + ht + hd + mul_nonneg hQ.le (add_nonneg he₁ he₂) +
    (ℓ₁ + ℓ₂) * fisher_cancel hg hη - β * rank_cancel hg hg1 η +
    δ * constant_term hg hg1 hη

end Letters.Price
