import Six.DirectSimScales
import Six.HighMask

/-! A high test vector lifted to the original signal space. The lift
preserves the norm and lies in the kernel of the low projection. -/
noncomputable section
namespace Six.MeanWindowHigh

open MeasureTheory ProbabilityTheory Letters.Channel GaussianInputs FrameLabel DirectSim
  Comparison Frames FrameCov FrameBridge Finset Real FineRotation CrossWeak
open scoped Classical RealInnerProductSpace

variable {n : ℕ} {ι : Type} [Fintype ι] (e : OrthonormalBasis ι ℝ (Space n))
    (S : Finset ι)

local notation "m" => Fintype.card S
local notation "f" => Fintype.equivFin S

def extend (u : Space m) := ∑ i, u i • e ((f).symm i).val

theorem extend_inner (u : Space m) (z : Space n) :
    ⟪extend e S u,z⟫ = ⟪u,project e S z⟫ := by
  simp only [extend,sum_inner,real_inner_smul_left]
  conv_rhs => simp only [PiLp.inner_apply,Real.inner_apply]
  rfl

theorem extend_project (u : Space m) : project e S (extend e S u) = u := by
  ext i
  change ⟪e ((f).symm i).val,extend e S u⟫ = _
  have he (j : Fin m) : ((f).symm i).val = ((f).symm j).val ↔ i = j :=
    (Subtype.val_injective.comp (f).symm.injective).eq_iff
  simp only [extend,inner_sum,real_inner_smul_right,e.inner_eq_ite,he]
  simp

theorem extend_norm (u : Space m) : ‖extend e S u‖^2 = ‖u‖^2 := by
  rw [← real_inner_self_eq_norm_sq, extend_inner, extend_project,real_inner_self_eq_norm_sq]

theorem extend_ker (P : Space n →ₗ[ℝ] Space n) (hp : ∀ i ∈ S, P (e i) = 0)
    (u : Space m) : P (extend e S u) = 0 := by
  rw [extend,map_sum]
  refine sum_eq_zero fun i _ => ?_
  rw [map_smul,hp _ ((f).symm i).property,smul_zero]

def direction (a : Fin m → ℝ) (u : Space m) := extend e S (diag (DirectSim.basis m) a u)

theorem direction_inner (a : Fin m → ℝ) (u : Space m) (z : Space n) :
    ⟪direction e S a u,z⟫ = ⟪u,diag (DirectSim.basis m) a (project e S z)⟫ := by
  rw [direction,extend_inner,diag_symm]

theorem direction_sq (a : Fin m → ℝ) (u : Space m) :
    ‖direction e S a u‖^2 = ∑ i, a i^2 * u i^2 := by
  rw [direction,extend_norm,EuclideanSpace.real_norm_sq_eq]
  simp only [HighShared.diag_apply,mul_pow]

theorem direction_upper {a : Fin m → ℝ} {M : ℝ} (ha : ∀ i, a i^2 ≤ M) (u : Space m) :
    ‖direction e S a u‖^2 ≤ M*‖u‖^2 := by
  rw [direction_sq,EuclideanSpace.real_norm_sq_eq,mul_sum]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (ha i) (sq_nonneg _)

theorem direction_lower {a : Fin m → ℝ} {M : ℝ} (ha : ∀ i, M ≤ a i^2) (u : Space m) :
    M*‖u‖^2 ≤ ‖direction e S a u‖^2 := by
  rw [direction_sq,EuclideanSpace.real_norm_sq_eq,mul_sum]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (ha i) (sq_nonneg _)

variable (k : Constants) (v : Reference) (b : Heats) {δ : ℝ}

theorem lower_private (hv : Valid v δ) : v.g/4 ≤ (dA k v b)^2 := by
  rw [dA_sq k v b hv]
  apply (le_div_iff₀ (add_pos_of_pos_of_nonneg (main_pos v hv) k.θ_nonneg)).mpr
  rw [div_mul_eq_mul_div,mul_add,PhasePrice.P0,mul_div_cancel₀ _ hv.hg.ne']
  linarith only [hv.hδ,(abs_lt.mp hv.near.s_close).2,exp_one_lt_three,
    hv.hg',mul_le_of_le_one_right hv.hg.le k.θ_le,(ell_bounds b).1]

theorem lower_shared (hv : Valid v δ) : v.g/4 ≤ (dE v b)^2 := by
  rw [dE_sq v b hv]
  apply (le_div_iff₀ (zero_lt_one.trans_le (shared_lower v hv))).mpr
  have he : v.z-v.g^2*v.r ≤ 4 := by
    linarith only [hv.hδ,(abs_lt.mp hv.near.z_close).2,exp_one_lt_three,
      mul_nonneg (sq_nonneg v.g) (by linarith only [hv.near.r_lo] : 0 ≤ v.r)]
  linarith only [mul_le_mul_of_nonneg_left he hv.hg.le,
    mul_le_mul_of_nonneg_right (ell_bounds b).1 hv.hg.le]

end Six.MeanWindowHigh
