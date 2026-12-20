import Six.Near
import Six.Noisy
import Six.Schedule
import Six.Slope

/-! On each changed plane a dimension in the shared block and a
dimension in the low block are both available. Their price deficits
add, even if one vanishes. -/

noncomputable section

namespace Six

open Filter Real Set Letters.Operational
open scoped Topology

namespace Joins

/-- Block dimensions i,j,k, changed plane count u and scaled energy E
outside L after contraction. On the left are the original words. -/
def FourBound (a b g β α S A L : ℝ) : Prop :=
  ∀ n : ℕ, 0 < n → ∀ x y : Word n,
    ∃ i j k u E : ℝ, i+j+k = n ∧ 0 ≤ i ∧ 0 ≤ u ∧ u ≤ j ∧ u ≤ k ∧
      (i+j)/4 ≤ E ∧
      Φ a b g α x y ≤ i*S+j*A+k*L + u*(√g/16) - (α-β)*E

/-- Local comparison at stationary parameters, before ordering their prices. -/
def Comparison (δ g : ℝ) : Prop :=
  ∀ {a b β α h z r s t p : ℝ}, a^2 = g → b^2 = g →
    Near δ g β h z r s t → β ≤ α → α ≤ 10 → 0 ≤ p →
    α*g*((1+g)*p+g)*(1+p) = 1 →
    FourBound a b g β α (WS g β h s t) (WA g β h z r) (WL g α p)

def Master : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ δ < 1/100 ∧ ∀ᶠ g : ℝ in 𝓝[>] 0, Comparison δ g

def Supports (a b g α w : ℝ) : Prop :=
  ∀ n : ℕ, 0 < n → ∀ x y : Word n, Φ a b g α x y ≤ n*w

variable {a b g α β S A L w w₀ δ h z r s t p : ℝ}

theorem FourBound.supports (hB : FourBound a b g β α S A L)
    (hs : S ≤ w₀) (ha : A ≤ w₀) (hl : L ≤ w)
    (hg : √g/16 ≤ (w₀-A)+(w-L)) (hab : β ≤ α) (hw : w₀-(α-β)/4 ≤ w) :
    Supports a b g α w := by
  intro n hn x y
  obtain ⟨i,j,k,u,E,he,hi,hu,hu',hv',hE,hbound⟩ := hB n hn x y
  rw [← he]
  apply hbound.trans
  linarith only [mul_le_mul_of_nonneg_left hs hi,
    mul_le_mul_of_nonneg_right hu' (sub_nonneg.mpr ha),
    mul_le_mul_of_nonneg_right hv' (sub_nonneg.mpr hl),
    mul_le_mul_of_nonneg_left hg hu,
    mul_le_mul_of_nonneg_left hE (sub_nonneg.mpr hab),
    mul_le_mul_of_nonneg_left hw (add_nonneg hi (hu.trans hu'))]

theorem Supports.upper (h : Supports a b g α w) (ha : a^2 = g) (hb : b^2 = g) (hg : 0 < g)
    (hα : 0 ≤ α) {P : ℝ} (hP : 0 ≤ P) :
    sumCapacity a b P P ≤ -log g + α*(g^2*P) + w/2 :=
  price ha hb hg hα hP h

theorem slope_range (hδ : δ < 1/100) (hn : Near δ g α h z r s t) :
    α ∈ Icc (1/4 : ℝ) 10 := by
  have h₁ : 1/3 < (exp 1)⁻¹ := by
    rw [← one_div]
    exact one_div_lt_one_div_of_lt (exp_pos _) (by linarith [exp_one_lt_d9])
  have h₂ : (exp 1)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith [exp_one_gt_d9])
  obtain ⟨hl,hu⟩ := abs_lt.mp hn.slope
  constructor <;> linarith

theorem low_loss (hg : 0 < g) (hg' : g < 1/10000) (hα : α ∈ Icc (1/4:ℝ) 10) :
    WL g α (LowContact.power g α) ≤ -√g := by
  have hu := (abs_le.mp (LowContact.uniform_price hg (by linarith) hα)).2
  have hα' : 1/2 ≤ √α := by
    rw [Real.le_sqrt (by norm_num) (by linarith [hα.1])]
    linarith [hα.1]
  have hv : √g ≤ 1/100 := by
    rw [Real.sqrt_le_iff]
    constructor <;> linarith
  have hm := mul_le_mul_of_nonneg_right hv (sqrt_nonneg g)
  rw [mul_self_sqrt hg.le] at hm
  linarith only [hu, hm, mul_le_mul_of_nonneg_right hα' (sqrt_nonneg g), sqrt_nonneg g]

theorem shared_support (H : Comparison δ g) (hδ : δ < 1/100) (ha : a^2 = g) (hb : b^2 = g)
    (hg : 0 < g) (hg' : g < 1/10000) (hn : Near δ g α h z r s t)
    (hs : WS g α h s t ≤ WA g α h z r) (hw : -√g/2 ≤ WA g α h z r) :
    Supports a b g α (WA g α h z r) := by
  have hα := slope_range hδ hn
  obtain ⟨hpos,hp⟩ := LowContact.compact_power hg (by linarith) hα
  have hB := H ha hb hn le_rfl hα.2 (zero_le_one.trans hp.le)
    (LowContact.stationary_power hg hpos.1)
  have hl := low_loss hg hg' hα
  exact hB.supports hs le_rfl (by linarith [sqrt_nonneg g])
    (by linarith [sqrt_nonneg g]) le_rfl (by simp)

end Joins

end Six

