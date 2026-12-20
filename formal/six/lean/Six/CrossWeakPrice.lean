import Six.WeakTrials

/-! # One coefficient for all the changes in the weak comparison -/

noncomputable section
namespace Six.CrossWeak

open Comparison TerminalRows

variable (k : Constants) (v : Reference) (b : Heats) (f : Frame) (i z : Row) (K : ℝ)

def price := 640 + 42*(b.d/2)*K

def ownCost := (b.d/2)*K*v.g*(residual v i z + k.θ*f.B)

def crossCost := 2 * (64 * weakError v f i z +
  (3 * v.g^2 * z.T + 5 * (2 * (ownCost k v b f z i K + 9 * z.G))))

theorem price_nonneg (hK : 0 ≤ K) : 0 ≤ price b K := by
  have ht : 0 < b.d := mul_pos (Real.exp_pos _) b.η_pos
  unfold price
  positivity

theorem error_bounds (hg : 0 ≤ v.g) (hT : 0 ≤ z.T) :
    0 ≤ weakError v f i z ∧ z.G ≤ weakError v f i z ∧
    v.g^2*z.T ≤ weakError v f i z ∧
    v.g*(residual v i z+k.θ*f.B) ≤ weakError v f i z := by
  have hr : 0 ≤ residual v i z := add_nonneg (add_nonneg i.heB z.heB)
    (mul_nonneg hg (add_nonneg i.hDstar z.hDstar))
  have hs : v.g * (k.θ * f.B) ≤ v.g*f.B :=
    mul_le_mul_of_nonneg_left (mul_le_of_le_one_left f.hB k.θ_le) hg
  unfold weakError
  refine ⟨?_,?_,?_,?_⟩ <;> linarith only [z.hG, mul_nonneg hg z.hD, mul_nonneg hg hr,
    mul_nonneg hg f.hB,mul_nonneg (sq_nonneg v.g) hT, hs]

theorem price_bound (hg : 0 ≤ v.g) (hT : 0 ≤ z.T) (hK : 0 ≤ K) :
    2 * (crossCost k v b f i z K + ownCost k v b f i z K) ≤ price b K * weakError v f i z := by
  obtain ⟨hn,hG,hT',he⟩ := error_bounds k v f i z hg hT
  have ht : 0 < b.d := mul_pos (Real.exp_pos _) b.η_pos
  have hh := mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (b.d/2)*K)
  have hr : residual v z i = residual v i z := by unfold Comparison.residual; ring
  unfold price crossCost ownCost
  rw [hr]
  linarith only [hn,hG,hT',hh]

end Six.CrossWeak
