import Six.PaperFourth

/-! The six sum-capacity formulas with physical power P. -/

noncomputable section

namespace Six

open Letters.Operational Real Set

variable {g a b : ℝ}

/-- The ranges overlap at each transition, so the two neighboring
expressions both give sum capacity there. Only m is in scaled units. -/
def PaperFormulas (D : Plan g) (a b : ℝ) : Prop :=
  ∀ P : ℝ, 0 ≤ P →
    let m := g^2 * P
    let C := sumCapacity a b P P
    (m ∈ Icc 0 D.mL → C = log (1 + P / (1 + g*P))) ∧
    (m ∈ Icc D.mL D.mS → C = D.affine m) ∧
    (m ∈ Icc D.mS D.mMinus → C = log (1 + 2*P) / 2) ∧
    (m ∈ Icc D.mMinus D.mPlus → C = PaperFourth.B g P) ∧
    (m ∈ Icc D.mPlus (g^2 * star g) → C = log (g * H g P / (1 + x g P))) ∧
    (star g ≤ P → C = log (H g P * (1+g)^2 / (4*g)) / 2)

theorem PaperFormulas.of_capacity (D : Plan g) (ha : a^2 = g) (hb : b^2 = g)
    (hcap : ∀ P : ℝ, 0 ≤ P → sumCapacity a b P P = D.rate (g^2 * P)) :
    PaperFormulas D a b := by
  intro P hP m C
  have he : m / g^2 = P := mul_div_cancel_left₀ _ (pow_ne_zero _ D.pos.ne')
  have hc : C = D.rate m := hcap P hP
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hm
    rw [hc, D.rate_noise hm.2, he]
    rfl
  · intro hm
    exact hc.trans (D.rate_affine hm.1 hm.2)
  · intro hm
    rw [hc, D.rate_division hm.1 hm.2, he]
    rfl
  · intro hm
    exact hc.trans (PaperFourth.B_eq_rate D ha hb hm hc).symm
  · intro hm
    rw [hc, D.rate_fifth hm.1 hm.2, he]
    rfl
  · intro hstar
    have hm : D.mStar ≤ m := mul_le_mul_of_nonneg_left hstar (sq_nonneg g)
    rw [hc, D.rate_sixth hm, he]
    rfl

end Six
