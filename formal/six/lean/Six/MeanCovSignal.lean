import Six.MeanCovBasic
import Six.MeanCovGeometry

/-! Read the scaled block of the word covariance in the high axes. -/

noncomputable section
namespace Six.MeanCov
open MeasureTheory Letters Letters.Channel Real FrameCov Frames FrameLabel Finset Comparison
  DirectSim CrossWeak TerminalRows PilotCharge
open scoped Classical RealInnerProductSpace

variable {n : ℕ} (x : Word n) {P Q : Space n →ₗ[ℝ] Space n} (d : Planes.Decomposition P Q)
    (w : ℝ) (j : Bool) (v : Reference) (k : Constants) (b : Heats)

local notation "f" => FrameLabel.direct d w (!j)
local notation "T" => parts d w (!j)
local notation "m" => Fintype.card T
local notation "a" => dA k v b
local notation "c" => dE v b
local notation "H" => highSignal d w j a c
local notation "D" => DirectSim.scale d w j a c

theorem signal_apply (z : Space n) (l : Fin m) :
    (H) z l = (D) l * ⟪(f) ((Fintype.equivFin T).symm l).val,z⟫ := by
  have he := FineRotation.diag_inner (DirectSim.basis m) D l (project f T z)
  simp only [DirectSim.basis,EuclideanSpace.basisFun_inner] at he
  exact he

theorem signal_bound {ι : Type} [Fintype ι] (e : OrthonormalBasis ι ℝ (Space n))
    (S : Finset ι) {δ : ℝ} (hv : Valid v δ) (hp : (lowProj d w j).IsSymmetric)
    (hs : ∀ i ∈ S, lowProj d w j (e i) = e i) :
    v.g * cross x.p.dist (project e S ∘ x.X) (H ∘ x.X) ≤
      3 * crossSq x v.g (lowProj d w j) f := by
  refine le_trans (le_of_eq ?_) (geometry x v.g e S f T (lowProj d w j)
    hp hs (high_axis d w j) D (scale_bound d w j v k b hv) hv.hg.le)
  unfold cross
  refine congrArg (v.g * ·) (sum_congr rfl fun i _ =>
    sum_congr rfl fun l _ => congrArg (· ^ 2) ?_)
  rw [Entropy.Law.integral_dist,Word.cov_inner,mul_sum]
  refine sum_congr rfl fun u _ => ?_
  simp only [Function.comp_apply,smul_eq_mul,signal_apply]
  change x.p.prob u * (⟪e ((Fintype.equivFin S).symm i).val,x.X u⟫ * _) = _
  ring

end Six.MeanCov
