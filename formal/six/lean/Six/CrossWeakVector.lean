import Six.CrossWeakMoment

/-! # Squared distance between two projected finite words

All block coordinates use the ordering of the received observation.
-/

noncomputable section
namespace Six.CrossWeak

open Letters.Channel Real Finset FrameCov FrameLabel FineRotation MeasureTheory
open scoped Classical RealInnerProductSpace

variable {n : ℕ} {ι : Type} (A : Finset ι)

local notation "V" => Space (Fintype.card A)
local notation "b" => EuclideanSpace.basisFun (Fin (Fintype.card A)) ℝ

def diagonal (r : ι → ℝ) : V →L[ℝ] V :=
  diag b (fun i => r ((Fintype.equivFin A).symm i).val)

theorem diagonal_apply (r : ι → ℝ) (u : V) (i : Fin (Fintype.card A)) :
    diagonal A r u i = r ((Fintype.equivFin A).symm i).val * u i := by
  simpa only [diagonal, EuclideanSpace.basisFun_inner] using
    diag_inner b (fun l => r ((Fintype.equivFin A).symm l).val) i u

theorem diagonal_one (u : V) : diagonal A (fun _ => 1) u = u := by
  rw [diagonal, diag_const, one_smul]

theorem diagonal_bound (r : ι → ℝ) (h : ∀ i ∈ A, r i ^ 2 ≤ 1) (u : V) :
    ‖diagonal A r u‖^2 ≤ ‖u‖^2 := by
  simp only [EuclideanSpace.real_norm_sq_eq, diagonal_apply, mul_pow]
  exact sum_le_sum fun i _ => mul_le_of_le_one_left (sq_nonneg _)
    (h _ ((Fintype.equivFin A).symm i).property)

variable [Fintype ι] (e f : OrthonormalBasis ι ℝ (Space n)) (r : ι → ℝ)

theorem distance (z : Space n) :
    ‖project e A z - diagonal A r (project f A z)‖^2 =
      ∑ i ∈ A, ⟪e i - r i • f i,z⟫^2 := by
  rw [EuclideanSpace.real_norm_sq_eq, ← Equiv.sum_comp (Fintype.equivFin A)
    (fun i => ((project e A z - diagonal A r (project f A z)) i)^2)]
  simp only [PiLp.sub_apply, diagonal_apply, project, LinearMap.coe_mk, AddHom.coe_mk,
    Equiv.symm_apply_apply, inner_sub_left, real_inner_smul_left]
  exact A.sum_attach (fun i => (⟪e i,z⟫ - r i * ⟪f i,z⟫)^2)

theorem cost (x : Word n) :
    (∫ m, ‖project e A (x.X m) - diagonal A r (project f A (x.X m))‖^2 ∂x.p.dist) =
      ∑ i ∈ A, axisPower x (e i - r i • f i) := by
  simp_rw [distance, axisPower_integral]
  exact integral_finsetSum _ (fun i _ => Integrable.of_finite)

theorem cost_one (x : Word n) :
    (∫ m, ‖project e A (x.X m) - project f A (x.X m)‖^2 ∂x.p.dist) =
      ∑ i ∈ A, axisPower x (e i - f i) := by
  simpa only [diagonal_one, one_smul] using cost A e f (fun _ => 1) x

end Six.CrossWeak
