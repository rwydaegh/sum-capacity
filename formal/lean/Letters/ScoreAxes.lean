import Letters.Sender
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-! Orthogonal projections and the corresponding split of a finite letter.
The second factor in the new coordinates contains the active axes. -/
noncomputable section

namespace Letters.ScoreAxes

open Channel InnerProductSpace Finset MeasureTheory
open scoped RealInnerProductSpace

variable {n : ℕ} (e : OrthonormalBasis (Fin n) ℝ (Space n)) (s : Finset (Fin n))

/-- Keep the components of a letter on the axes in `s`. -/
def proj : Space n →L[ℝ] Space n := ∑ i ∈ s, rankOne ℝ (e i) (e i)

theorem proj_inner (x y : Space n) :
    ⟪proj e s x, y⟫ = ∑ i ∈ s, ⟪x, e i⟫ * ⟪e i, y⟫ := by
  simp only [proj, _root_.sum_apply, sum_inner, inner_left_rankOne_apply]

theorem proj_symm (x y : Space n) : ⟪proj e s x, y⟫ = ⟪x, proj e s y⟫ := by
  simp only [proj, _root_.sum_apply, sum_inner, inner_sum, inner_left_rankOne_apply,
    inner_right_rankOne_apply]

theorem proj_add_compl : proj e s + proj e sᶜ = ContinuousLinearMap.id ℝ (Space n) := by
  rw [proj, proj, sum_add_sum_compl, e.sum_rankOne_eq_id]

theorem proj_pair (x y : Space n) :
    ⟪proj e s x, y⟫ + ⟪proj e sᶜ y, x⟫ = ⟪x, y⟫ := by
  rw [real_inner_comm x (proj e sᶜ y), ← proj_symm, proj_inner, proj_inner,
    sum_add_sum_compl, e.sum_inner_mul_inner]

theorem inner_proj (i : Fin n) (x : Space n) :
    ⟪e i, proj e s x⟫ = if i ∈ s then ⟪e i, x⟫ else 0 := by
  simp only [proj, _root_.sum_apply, inner_sum, inner_right_rankOne_apply]
  simp [e.inner_eq_ite]

theorem proj_sq (x : Space n) :
    ‖proj e s x‖ ^ 2 = ∑ i ∈ s, ⟪e i, x⟫ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, proj_inner]
  refine sum_congr rfl fun i hi => ?_
  rw [inner_proj, ite_eq_left hi, real_inner_comm x, sq]

theorem proj_idem (x : Space n) : proj e s (proj e s x) = proj e s x := by
  apply e.repr.injective
  ext i
  by_cases h : i ∈ s <;> simp [OrthonormalBasis.repr_apply_apply, inner_proj, h]

theorem proj_self (x : Space n) : ⟪proj e s x, x⟫ = ‖proj e s x‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← proj_symm, proj_idem]

theorem proj_norm_le (x : Space n) : ‖proj e s x‖ ≤ ‖x‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), proj_sq, ← e.sum_sq_inner_right x]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)

theorem proj_energy (u : Sender n) {t : ℝ} (hf : MemLp (fun p => u.f t p.1 p.2) 2 u.law) :
    (∫ p, ‖proj e s (u.f t p.1 p.2)‖ ^ 2 ∂u.law) = ∑ i ∈ s, u.projected t (e i) := by
  simp_rw [proj_sq, Sender.projected]
  exact integral_finsetSum _ (fun i _ => (hf.const_inner (𝕜 := ℝ) (e i)).integrable_sq)

private def axes : Fin (n - s.card) ⊕ Fin s.card ≃ Fin n :=
  let c : {i : Fin n // i ∉ s} ≃ Fin (n - s.card) :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_subtype_compl, Fintype.card_coe,
      Fintype.card_fin])
  (Equiv.sumComm _ _).trans ((s.equivFin.symm.sumCongr c.symm).trans (Equiv.sumCompl (· ∈ s)))

private def pairBasis : OrthonormalBasis (Fin (n - s.card) ⊕ Fin s.card) ℝ
    (WithLp 2 (Space (n - s.card) × Space s.card)) :=
  (EuclideanSpace.basisFun _ ℝ).prod (EuclideanSpace.basisFun _ ℝ)

def coords : Space n ≃ₗᵢ[ℝ] WithLp 2 (Space (n - s.card) × Space s.card) :=
  e.equiv (pairBasis s) (axes s).symm

theorem coords_active (x : Space n) (i : Fin s.card) :
    ⟪EuclideanSpace.basisFun _ ℝ i, ShiftLaw.active (coords e s) x⟫ =
      ⟪e (s.equivFin.symm i).val, x⟫ := by
  have he : coords e s (e (s.equivFin.symm i).val) = pairBasis s (Sum.inr i) := by
    change coords e s (e (axes s (Sum.inr i))) = _
    rw [coords, OrthonormalBasis.equiv_apply_basis, Equiv.symm_apply_apply]
  rw [← (coords e s).inner_map_map (e (s.equivFin.symm i).val) x, he]
  change ⟪EuclideanSpace.basisFun _ ℝ i, (coords e s x).ofLp.2⟫ = _
  simp [pairBasis, WithLp.prod_inner_apply]

theorem sum_sq_active (x : Space n) :
    ∑ i ∈ s, ⟪e i, x⟫ ^ 2 = ‖ShiftLaw.active (coords e s) x‖ ^ 2 := by
  rw [← (EuclideanSpace.basisFun _ ℝ).sum_sq_inner_right, ← s.sum_attach,
    attach_eq_univ]
  simp_rw [coords_active]
  exact (s.equivFin.symm.sum_comp (fun i : s => ⟪e i.val, x⟫ ^ 2)).symm

theorem sum_sq_inactive (x : Space n) :
    ∑ i ∈ sᶜ, ⟪e i, x⟫ ^ 2 = ‖ShiftLaw.inactive (coords e s) x‖ ^ 2 := by
  apply add_right_cancel (b := ‖ShiftLaw.active (coords e s) x‖ ^ 2)
  rw [← sum_sq_active e s, sum_compl_add_sum, e.sum_sq_inner_right, sum_sq_active e s]
  exact ((coords e s).norm_map x ▸ WithLp.prod_norm_sq_eq_of_L2 (coords e s x))

end Letters.ScoreAxes
