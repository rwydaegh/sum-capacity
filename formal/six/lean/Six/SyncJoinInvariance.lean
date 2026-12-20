import Six.SyncJoinTransform
import Six.SyncJoinGeometry

/-! The diagonalizing rotation used by the covariance argument
leaves both scalar observables unchanged. Thus the comparison with
the direct estimator uses the original common noise coordinates. -/

noncomputable section
namespace Six.SyncJoin
open MeasureTheory ProbabilityTheory Letters Letters.Channel Letters.Entropy
  Real SyncGradient SyncSeparation Finset
open scoped RealInnerProductSpace

variable {n m : ℕ} (O : Space m ≃ₗᵢ[ℝ] Space m)
  {ι : Type} [Fintype ι] (p : Law ι)

local notation "L" => liftHigh n O
local notation "γ" => stdGaussian (Space (n+m))
local notation "E" => Space (n+m)

private theorem tensor_change (I : Finset (Fin (n+m))) (f g : ι → E → E)
    (hf : ∀ a i, MemLp (fun z => f a z i) 2 γ)
    (hg : ∀ a i, MemLp (fun z => g a z i) 2 γ)
    (he : ∀ a z, g a (L z) = L (f a z))
    (hI : ∀ y, (∑ i ∈ I, (L y i)^2) = ∑ i ∈ I, (y i)^2) :
    (∑ i ∈ I, ∑ a, p.prob a * ∫ z, g a z i ^ 2 ∂γ) =
      ∑ i ∈ I, ∑ a, p.prob a * ∫ z, f a z i ^ 2 ∂γ := by
  rw [sum_comm, sum_comm (s := I)]
  refine sum_congr rfl fun a _ => ?_
  rw [← mul_sum, ← mul_sum, ← integral_finsetSum I (fun i _ => (hg a i).integrable_sq),
    ← integral_finsetSum I (fun i _ => (hf a i).integrable_sq)]
  have hi : Integrable (fun z => ∑ i ∈ I, g a z i ^ 2) γ :=
    integrable_finsetSum I fun i _ => (hg a i).integrable_sq
  rw [← (lift_std O n).hasLaw.integral_comp hi.aestronglyMeasurable]
  refine congrArg (p.prob a * ·) (integral_congr_ae (ae_of_all _ fun z => ?_))
  change (∑ i ∈ I, g a (L z) i ^ 2) = ∑ i ∈ I, f a z i ^ 2
  rw [he,hI]

variable (x₀ : ι → Space (n+m)) (S : Fin (n+m) → ℝ)

def centeredVec (a : ι) (z : E) :=
  residualVec p x₀ S a z - ∑ b, p.prob b • residualVec p x₀ S b z

theorem centered_coord_eq (a : ι) (z : E) (i : Fin (n+m)) :
    centeredVec p x₀ S a z i = R (axes (n+m)) p x₀ S i a z -
      ∑ b, p.prob b * R (axes (n+m)) p x₀ S i b z := by
  change EuclideanSpace.proj i (residualVec p x₀ S a z -
    ∑ b, p.prob b • residualVec p x₀ S b z) = _
  rw [map_sub,map_sum]
  exact congrArg₂ (· - ·) (residual_coord p x₀ S a z i) (sum_congr rfl fun b _ =>
    congrArg (p.prob b * ·) (residual_coord p x₀ S b z i))

theorem centered_lp (a : ι) (i : Fin (n+m)) :
    MemLp (fun z => centeredVec p x₀ S a z i) 2 γ := by
  simp_rw [centered_coord_eq]
  exact (R_lp (axes (n+m)) p x₀ S i a).sub
    (memLp_finsetSum univ fun b _ => (R_lp (axes (n+m)) p x₀ S i b).const_smul (p.prob b))

theorem raw_lp (a : ι) (i : Fin (n+m)) :
    MemLp (fun z => residualVec p x₀ S a z i) 2 γ := by
  simp_rw [residual_coord]
  exact R_lp (axes (n+m)) p x₀ S i a

variable {c : ℝ} (hs : ∀ i, S (Fin.natAdd n i) = c)

include hs in
theorem η_rotate :
    (∑ i, η (axes (n+m)) p (L ∘ x₀) S i) = ∑ i, η (axes (n+m)) p x₀ S i := by
  have he (a : ι) (z : E) : centeredVec p (L ∘ x₀) S a (L z) = L (centeredVec p x₀ S a z) := by
    simp only [centeredVec,residual_lift O p x₀ S hs,map_sub,map_sum,map_smul]
  have hi (y : E) : (∑ i, (L y i)^2) = ∑ i, (y i)^2 := by
    rw [← norm_sq_coord,← norm_sq_coord,lift_norm]
  have hu := tensor_change O p univ _ _ (centered_lp p x₀ S) (centered_lp p (L ∘ x₀) S) he hi
  simpa only [centered_coord_eq,η] using hu

include hs in
theorem fast_rotate :
    (∑ i ∈ highs n m, e_sq (axes (n+m)) p (L ∘ x₀) S i) =
      ∑ i ∈ highs n m, e_sq (axes (n+m)) p x₀ S i := by
  have hi (y : E) : (∑ i ∈ highs n m, (L y i)^2) = ∑ i ∈ highs n m, (y i)^2 := by
    rw [high_sum,high_sum]
    change (∑ i, sndMap n m (L y) i ^ 2) = ∑ i, sndMap n m y i ^ 2
    rw [← norm_sq_coord,← norm_sq_coord,lift_high,O.norm_map]
  have hu := tensor_change O p (highs n m) _ _ (raw_lp p x₀ S)
    (raw_lp p (L ∘ x₀) S) (residual_lift O p x₀ S hs) hi
  simpa only [residual_coord,e_sq] using hu

namespace Setup
variable (s : Setup n m) (lam : ℝ) (Z : Word (n+m))

theorem heat_high (w : ℝ) (i : Fin m) : s.oppositeHeat lam w (Fin.natAdd n i) = exp w := by
  rw [oppositeHeat,run,Sync.full,Setup.L,cat_right]
  rfl

theorem quick_rotate : s.quick lam (rotate O Z) = s.quick lam Z := by
  funext w
  exact fast_rotate O Z.p Z.X (s.oppositeHeat lam w) (s.heat_high lam w)

theorem variance_eq (h : s.early) :
    s.variance lam Z = ∫ w in J, ∑ i, η (axes (n+m)) Z.p Z.X (s.oppositeHeat lam w) i := by
  exact (integral_finsetSum univ (fun i _ => integrableOn_η (axes (n+m)) Z.p Z.X i
    (show IsCompact J from isCompact_Icc) (s.heat_deriv lam h) (s.heat_pos lam h))).symm

theorem variance_rotate (h : s.early) :
    s.variance lam (rotate O Z) = s.variance lam Z := by
  rw [variance_eq s lam _ h,variance_eq s lam _ h]
  exact integral_congr_ae (ae_of_all _ fun w =>
    η_rotate O Z.p Z.X (s.oppositeHeat lam w) (s.heat_high lam w))

end Setup
end Six.SyncJoin
