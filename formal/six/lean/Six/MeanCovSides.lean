import Six.MeanCovGeometry

/-! Obtain the two individual covariance hypotheses from the joint
geometry estimate. Only the first sender changes low subspace. -/

noncomputable section
namespace Six.MeanCov

open Letters.Channel FrameBridge FrameLabel FrameCov Frames Comparison Real
open scoped Classical

variable {n : ℕ} (x y : Word n) (k : Constants) (v : Reference)
    (d : Planes.Decomposition (low x v.g) (low y v.g))

local notation "w" => width k v.g
local notation "f" => common x y k v d

theorem sides
    (h : ∀ {ι ι' : Type} [Fintype ι] [Fintype ι']
      (e : OrthonormalBasis ι ℝ (Space n)) (e' : OrthonormalBasis ι' ℝ (Space n)),
      crossSq x v.g (newLow d w) e + crossSq y v.g (low y v.g) e' ≤
        8^2 * w * (u d w : ℝ)) :
    (lowProj d w false).IsSymmetric ∧
    crossSq x v.g (lowProj d w false) (FrameLabel.direct d w (!false)) ≤
      8^2 * (k.γ*√v.g*(f).u) ∧
    (lowProj d w true).IsSymmetric ∧
    crossSq y v.g (lowProj d w true) (FrameLabel.direct d w (!true)) ≤
      8^2 * (k.γ*√v.g*(f).u) := by
  have he := h (FrameLabel.direct d w (!false)) (FrameLabel.direct d w (!true))
  rw [crossSq_zero,add_zero,mul_assoc (8^2 : ℝ)] at he
  refine ⟨(newLow_projection d w).isSymmetric,he,(low_projection y v.g).isSymmetric,?_⟩
  change crossSq y v.g (low y v.g) _ ≤ _
  rw [crossSq_zero]
  exact mul_nonneg (sq_nonneg _) (mul_nonneg (width_nonneg k v.g) (f).hu)

end Six.MeanCov
