import Six.MeanCovSides

/-! The covariance assumptions for the two physical readings follow
from the same pair of word covariances. The frame and threshold are
those of the measured rows. -/

noncomputable section
namespace Six.MeanCov

open Letters.Channel FrameBridge FrameLabel FrameCov Frames Comparison Real
open scoped Classical RealInnerProductSpace

variable {n : ℕ}

structure Side (x : Word n) {P Q : Space n →ₗ[ℝ] Space n} (d : Planes.Decomposition P Q)
    (w : ℝ) (j : Bool) (k : Constants) (v : Reference) (f : Frame) : Prop where
  width_eq : f.B = Frames.B d w
  symm : (lowProj d w j).IsSymmetric
  bound : crossSq x v.g (lowProj d w j) (FrameLabel.direct d w (!j)) ≤
    8^2 * (k.γ*√v.g*f.u)

variable (x y : Word n) (k : Constants) (v : Reference)
    (d : Planes.Decomposition (low x v.g) (low y v.g))

local notation "w" => width k v.g
local notation "f" => common x y k v d

theorem side_pair
    (h : ∀ {ι ι' : Type} [Fintype ι] [Fintype ι']
      (e : OrthonormalBasis ι ℝ (Space n)) (e' : OrthonormalBasis ι' ℝ (Space n)),
      crossSq x v.g (newLow d w) e + crossSq y v.g (low y v.g) e' ≤
        8^2 * w * (u d w : ℝ)) :
    Side x d w false k v f ∧ Side y d w true k v f := by
  obtain ⟨hl,hx,hr,hy⟩ := sides x y k v d h
  exact ⟨⟨rfl,hl,hx⟩,⟨rfl,hr,hy⟩⟩

theorem side_pair_of_capped (hg : 0 ≤ v.g) (hc : Capped v.g 8 x y)
    (hw : w ≤ 1 / 32) :
    Side x d w false k v f ∧ Side y d w true k v f := by
  apply side_pair
  exact (geometry_cov x y v.g hg hc (by norm_num) (width_nonneg k v.g)
    (by linarith only [hw]) (by linarith only [hw]) d).2.2

/-- Each sender receives the same geometry hypotheses for the
directional bounds and for the mixed moments of the coupled word. -/
theorem geometry_pair (hg : 0 ≤ v.g) (hc : Capped v.g 8 x y)
    (hw : w ≤ 1 / 32) :
    (Side x d w false k v f ∧ FrameCov.Bounds x v.g (lowProj d w false) ∧
      ∀ z, ⟪z,sigma x v.g z⟫ ≤ 8*‖z‖^2) ∧
    (Side y d w true k v f ∧ FrameCov.Bounds y v.g (lowProj d w true) ∧
      ∀ z, ⟪z,sigma y v.g z⟫ ≤ 8*‖z‖^2) := by
  obtain ⟨hx,hy,hxy⟩ := geometry_cov x y v.g hg hc (by norm_num) (width_nonneg k v.g)
    (by linarith only [hw]) (by linarith only [hw]) d
  obtain ⟨h₁,h₂⟩ := side_pair x y k v d hxy
  exact ⟨⟨h₁,hx,sigma_le x y v.g hg hc⟩,⟨h₂,hy,sigma_le_right x y v.g hg hc⟩⟩

end Six.MeanCov
