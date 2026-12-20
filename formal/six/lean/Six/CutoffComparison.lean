import Six.Cutoff
import Six.Joins

/-! The local comparison only needs words with scaled covariance sum
bounded by eight times the identity. A common contraction at the full
slope precedes the split into blocks with different slopes. -/

noncomputable section
namespace Six.Joins

open Real

/-- The block comparison restricted to the common covariance cutoff. -/
def CappedFourBound (a b g β α S A L : ℝ) : Prop :=
  ∀ n : ℕ, 0 < n → ∀ x y : Word n, Capped g 8 x y →
    ∃ i j k u E : ℝ, i+j+k = n ∧ 0 ≤ i ∧ 0 ≤ u ∧ u ≤ j ∧ u ≤ k ∧
      (i+j)/4 ≤ E ∧
      Φ a b g α x y ≤ i*S+j*A+k*L + u*(√g/16) - (α-β)*E

def CappedComparison (δ g : ℝ) : Prop :=
  ∀ {a b β α h z r s t p : ℝ}, a^2 = g → b^2 = g →
    Near δ g β h z r s t → β ≤ α → α ≤ 10 → 0 ≤ p →
    α*g*((1+g)*p+g)*(1+p) = 1 →
    CappedFourBound a b g β α (WS g β h s t) (WA g β h z r) (WL g α p)

variable {a b g α β S A L δ : ℝ}

/-- The witnesses for the contracted pair also bound the original
penalized objective. No dimensions are lost by contracting the inputs. -/
theorem CappedFourBound.fourBound (h : CappedFourBound a b g β α S A L)
    (hg : 0 < g) (hα : 1 / 4 ≤ α) : FourBound a b g β α S A L := by
  intro n hn x y
  have ha : 0 < α := by linarith
  have hk : 2 / α ≤ 8 := (div_le_iff₀ ha).mpr (by linarith)
  obtain ⟨T, _, hΦ, hT⟩ := cutoff x y a b hg ha
  have hc : Capped g 8 (x.apply T) (y.apply T) :=
    fun z => (hT z).trans (mul_le_mul_of_nonneg_right hk (sq_nonneg _))
  obtain ⟨i, j, k, u, E, he, hi, hu, hj, hk', hE, hbound⟩ := h n hn _ _ hc
  exact ⟨i, j, k, u, E, he, hi, hu, hj, hk', hE, hΦ.trans hbound⟩

theorem CappedComparison.comparison (h : CappedComparison δ g)
    (hδ : δ < 1 / 100) (hg : 0 < g) : Comparison δ g := by
  intro a b β α q z r s t p ha hb hn hβα hα hp he
  exact (h ha hb hn hβα hα hp he).fourBound hg ((slope_range hδ hn).1.trans hβα)

end Six.Joins
