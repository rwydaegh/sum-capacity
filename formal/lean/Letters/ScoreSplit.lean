import Letters.ScoreAxes
import Letters.ScoreCorrelation
import Letters.ScoreUpper
import Letters.SenderMonotone
import Letters.Subspace
import Mathlib.Analysis.InnerProductSpace.Spectrum

/-! Compare the two unit score covariances in an eigenbasis of the first.
Assign each axis to the sender with smaller projected energy. In this
basis the diagonal product gives the exact mixed trace. Discarding the
off-diagonal squares of the second matrix only enlarges its residual. -/
noncomputable section

namespace Letters.ScoreSplit

open Channel ScoreAxes Mehler MeasureTheory ProbabilityTheory Finset
open scoped RealInnerProductSpace

variable {n : ℕ}

def weight (n : ℕ) (_ : Fin n) : ℝ := 1 / (n : ℝ)

theorem weight_nonneg (i : Fin n) : 0 ≤ weight n i := by
  unfold weight
  positivity

theorem weight_sum (hn : 0 < (n : ℝ)) : ∑ i, weight n i = 1 := by
  simp [weight, hn.ne']

theorem unweight (hn : 0 < (n : ℝ)) (f : Fin n → ℝ) :
    (n : ℝ) * (∑ i, weight n i * f i) = ∑ i, f i := by
  simp only [weight, ← mul_sum, ← mul_assoc, one_div, mul_inv_cancel₀ hn.ne', one_mul]

section Split

variable (p r : Fin n → ℝ)

/-- The first sender gets ties. -/
def chosen := univ.filter (fun i => p i ≤ r i)

theorem mem_chosen (i : Fin n) : i ∈ chosen p r ↔ p i ≤ r i := by
  simp [chosen]

theorem share_eq : Subspace.share (weight n) p r = ((chosen p r).card : ℝ) / n := by
  simp only [Subspace.share, mul_ite, mul_one, mul_zero, ← sum_filter]
  simp [chosen, weight, div_eq_mul_inv]

theorem share_compl (hn : 0 < (n : ℝ)) :
    1 - Subspace.share (weight n) p r = ((chosen p r)ᶜ.card : ℝ) / n := by
  rw [share_eq, card_compl, Fintype.card_fin,
    Nat.cast_sub (by simpa using card_le_univ (chosen p r)), sub_div, div_self hn.ne']

theorem active_sum (hn : 0 < (n : ℝ)) :
    (∑ i ∈ chosen p r, p i) + (∑ i ∈ (chosen p r)ᶜ, r i) =
      (n : ℝ) * Subspace.active (weight n) p r := by
  rw [Subspace.active, unweight hn, ← sum_add_sum_compl (chosen p r)]
  congr 1
  · exact sum_congr rfl fun i hi => (min_eq_left ((mem_chosen p r i).mp hi)).symm
  · exact sum_congr rfl fun i hi => (min_eq_right (le_of_not_ge
      (mt (mem_chosen p r i).mpr (mem_compl.mp hi)))).symm

theorem inactive_sum (hn : 0 < (n : ℝ)) :
    (∑ i ∈ (chosen p r)ᶜ, (1 - p i)) + (∑ i ∈ chosen p r, (1 - r i)) =
      (n : ℝ) * Subspace.inactive (weight n) p r := by
  rw [Subspace.inactive, unweight hn, ← sum_compl_add_sum (chosen p r)]
  congr 1
  · refine sum_congr rfl fun i hi => ?_
    rw [max_eq_left (le_of_not_ge (mt (mem_chosen p r i).mpr (mem_compl.mp hi)))]
  · refine sum_congr rfl fun i hi => ?_
    rw [max_eq_right ((mem_chosen p r i).mp hi)]

end Split

variable (u v : Sender n) (e : OrthonormalBasis (Fin n) ℝ (Space n))

def diag (u : Sender n) (e : OrthonormalBasis (Fin n) ℝ (Space n)) (i : Fin n) :=
  u.projected 1 (e i)

/-- The selected coordinate count really is the trace of the projection. -/
theorem proj_trace (s : Finset (Fin n)) :
    tr (proj e s) = (s.card : ℝ) := by
  rw [tr, LinearMap.trace_eq_sum_inner _ e]
  change (∑ i, ⟪e i, proj e s (e i)⟫) = _
  simp only [inner_proj, e.inner_eq_one, ← sum_filter]
  simp

/-- Trace of the projected Fisher matrix, in units per vector. -/
theorem proj_trace_matrix (s : Finset (Fin n)) {t : ℝ} (ht : 0 < t) :
    tr (proj e s * u.matrix t) = ∑ i ∈ s, u.projected t (e i) := by
  rw [tr, LinearMap.trace_eq_sum_inner _ e]
  change (∑ i, ⟪e i, proj e s (u.matrix t (e i))⟫) = _
  simp only [inner_proj, u.matrix_projected ht, ← sum_filter]
  simp

theorem active_energy (hn : 0 < (n : ℝ)) :
    let s := chosen (diag u e) (diag v e)
    (∫ p, ‖proj e s (u.f 1 p.1 p.2)‖ ^ 2 ∂u.law) +
      (∫ p, ‖proj e sᶜ (v.f 1 p.1 p.2)‖ ^ 2 ∂v.law) =
      (n : ℝ) * Subspace.active (weight n) (diag u e) (diag v e) := by
  dsimp only
  rw [proj_energy e _ u (u.memLp_f zero_lt_one), proj_energy e _ v (v.memLp_f zero_lt_one)]
  exact active_sum (diag u e) (diag v e) hn

theorem diag_mem (i : Fin n) : diag u e i ∈ Set.Icc (0 : ℝ) 1 :=
  u.projected_unit (e.norm_eq_one i)

theorem active_le (hn : 0 < (n : ℝ)) :
    let s := chosen (diag u e) (diag v e)
    (∫ p, ‖proj e s (u.f 1 p.1 p.2)‖ ^ 2 ∂u.law) +
      (∫ p, ‖proj e sᶜ (v.f 1 p.1 p.2)‖ ^ 2 ∂v.law) ≤
      (n : ℝ) * Subspace.risk (weight n) (diag u e) (diag v e) := by
  exact (active_energy u v e hn).trans_le (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (Subspace.trace_bound weight_nonneg (diag_mem u e) (diag_mem v e)).2.1) hn.le)

private theorem symm : (u.matrix 1).IsSymmetric :=
  u.matrix_symmetric zero_lt_one

private theorem diag_eq (i : Fin n) : ⟪e i, u.matrix 1 (e i)⟫ = diag u e i :=
  u.matrix_projected zero_lt_one _

/-- An orthonormal eigenbasis exists at every dimension, including zero. -/
def basis : OrthonormalBasis (Fin n) ℝ (Space n) :=
  (symm u).eigenvectorBasis finrank_euclideanSpace_fin

theorem basis_eigen (i : Fin n) :
    u.matrix 1 (basis u i) = diag u (basis u) i • basis u i := by
  let d : Module.finrank ℝ (Space n) = n := finrank_euclideanSpace_fin
  let a := (symm u).eigenvalues d i
  have he : u.matrix 1 (basis u i) = a • basis u i := (symm u).apply_eigenvectorBasis d i
  rw [← diag_eq, he, real_inner_smul_right, (basis u).inner_eq_one, mul_one]

theorem overlap_eq (hn : 0 < (n : ℝ)) :
    tr (u.matrix 1 * v.matrix 1) =
      (n : ℝ) * Subspace.overlap (weight n) (diag u (basis u)) (diag v (basis u)) := by
  rw [tr, LinearMap.trace_eq_sum_inner _ (basis u), Subspace.overlap, unweight hn]
  refine sum_congr rfl fun i _ => ?_
  change ⟪basis u i, u.matrix 1 (v.matrix 1 (basis u i))⟫ = _
  rw [← (symm u).apply_clm, basis_eigen, real_inner_smul_left, diag_eq]

theorem residual_eq (hn : 0 < (n : ℝ)) :
    tr (u.matrix 1) - tr (u.matrix 1 * u.matrix 1) =
      (n : ℝ) * Subspace.residual (weight n) (diag u (basis u)) := by
  rw [tr, tr, LinearMap.trace_eq_sum_inner _ (basis u), LinearMap.trace_eq_sum_inner _ (basis u),
    ← sum_sub_distrib, Subspace.residual, unweight hn]
  refine sum_congr rfl fun i _ => ?_
  change ⟪basis u i, u.matrix 1 (basis u i)⟫ -
    ⟪basis u i, u.matrix 1 (u.matrix 1 (basis u i))⟫ = _
  rw [← (symm u).apply_clm (basis u i) (u.matrix 1 (basis u i)),
    basis_eigen, real_inner_smul_left, real_inner_smul_right,
    (basis u).inner_eq_one]
  ring

theorem residual_le (hn : 0 < (n : ℝ)) :
    tr (u.matrix 1) - tr (u.matrix 1 * u.matrix 1) ≤
      (n : ℝ) * Subspace.residual (weight n) (diag u e) := by
  rw [tr, tr, LinearMap.trace_eq_sum_inner _ e, LinearMap.trace_eq_sum_inner _ e,
    ← sum_sub_distrib, Subspace.residual, unweight hn]
  refine sum_le_sum fun i _ => ?_
  change ⟪e i, u.matrix 1 (e i)⟫ - ⟪e i, u.matrix 1 (u.matrix 1 (e i))⟫ ≤ _
  rw [← (symm u).apply_clm (e i) (u.matrix 1 (e i)), real_inner_self_eq_norm_sq, diag_eq]
  have h := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm (e i) (u.matrix 1 (e i))) 2
  rw [sq_abs, diag_eq, e.norm_eq_one, one_mul] at h
  linarith only [h]

private theorem residual_nonneg :
    0 ≤ tr (u.matrix 1) - tr (u.matrix 1 * u.matrix 1) :=
  (integral_nonneg (fun _ => sq_nonneg _)).trans u.score_data.residual_energy

/-- The diagonal residuals cost at most one factor of the dimension
when converting both normalized energies to the units of the trace. -/
theorem error_le (hn : 0 < (n : ℝ)) :
    Real.sqrt ((tr (u.matrix 1) - tr (u.matrix 1 * u.matrix 1)) *
        (tr (v.matrix 1) - tr (v.matrix 1 * v.matrix 1))) ≤
      (n : ℝ) * Real.sqrt (Subspace.residual (weight n) (diag u e) *
        Subspace.residual (weight n) (diag v e)) := by
  have h := Real.sqrt_le_sqrt (mul_le_mul (residual_le u e hn) (residual_le v e hn)
    (residual_nonneg v) ((residual_nonneg u).trans (residual_le u e hn)))
  rw [mul_mul_mul_comm (n : ℝ) _ (n : ℝ), ← sq (n : ℝ), Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq hn.le] at h
  exact h

theorem score_lower (hn : 0 < (n : ℝ)) {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) :
    let p := diag u (basis u)
    let r := diag v (basis u)
    (n : ℝ) * (ρ * Subspace.overlap (weight n) p r -
      ρ ^ 2 * Real.sqrt (Subspace.residual (weight n) p * Subspace.residual (weight n) r)) ≤
      ∫ p, ⟪u.f 1 p.1.1 p.2.1, v.f 1 p.1.2 (ρ • p.2.1 + Real.sqrt (1 - ρ ^ 2) • p.2.2)⟫
        ∂(u.joint.dist.prod v.joint.dist).prod ((stdGaussian (Space n)).prod
          (stdGaussian (Space n))) := by
  dsimp only
  refine le_trans ?_ (u.score_correlation v hρ hρ1)
  rw [overlap_eq u v hn, mul_sub, mul_left_comm (n : ℝ) ρ, mul_left_comm (n : ℝ) (ρ ^ 2)]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left (error_le u v (basis u) hn)
    (sq_nonneg ρ)) _

/-- The score premise of the subspace risk bound. Only the information
of the two observed, labelled unit-noise mixtures enters the hypothesis. -/
theorem score_bound (hn : 0 < (n : ℝ)) {ρ Δ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hI : u.unitInfo v ρ ≤ ENNReal.ofReal (n * Δ / 2)) (hΔ : 0 ≤ Δ) :
    let p := diag u (basis u)
    let r := diag v (basis u)
    ρ * Subspace.overlap (weight n) p r -
      ρ ^ 2 * Real.sqrt (Subspace.residual (weight n) p * Subspace.residual (weight n) r) ≤
      Real.sqrt (2 * Δ * Subspace.risk (weight n) p r) := by
  let e := basis u
  let s := chosen (diag u e) (diag v e)
  exact le_of_mul_le_mul_left ((score_lower u v hn hρ hρ1).trans
    (u.score_upper v hρ hρ1 (proj e s) (proj e sᶜ) (proj_pair e s)
      hI hΔ (active_le u v e hn))) hn

end Letters.ScoreSplit
