import Six.MeanDegradeJoined

/-! A low test on the encoded source can be read in the two original
coordinate systems. Its squared norm decreases by at least a factor two. -/

noncomputable section
namespace Six.MeanWindowLow
open MeasureTheory ProbabilityTheory Letters Letters.Channel Real Finset
open scoped RealInnerProductSpace

open SyncJoin MeanDegrade HeatBlocks CostLow

variable {a l p c h r : ℕ} (e : Fin a ⊕ Fin l ≃ Fin p)
    (A : Space c ≃ₗᵢ[ℝ] Space a) (L : Space h ≃ₗᵢ[ℝ] Space l) (g : ℝ)
    (s : Setup p r)

theorem tests (z : Space p) :
    ∃ u : Space c, ∃ v : Space h, ‖u‖^2 + ‖v‖^2 = ‖z‖^2 ∧
      ∀ x y, ⟪z,arrange e A L g (x,y)⟫ = √g * (⟪u,x⟫ + ⟪v,y⟫) := by
  let u := A.symm (MeanDegrade.split e z).1
  let v := L.symm (MeanDegrade.split e z).2
  have he : z = (perm e).symm (stack (A u) (L v)) := by
    apply (MeanDegrade.split e).injective
    have hh := arrange_split e A L 1 u v
    rw [arrange_apply,sqrt_one,one_smul,one_smul] at hh
    rw [hh]
    simp only [u,v,LinearIsometryEquiv.apply_symm_apply]
  have hi (x : Space a) (y : Space l) (b : Space a) (d : Space l) :
      ⟪stack x y,stack b d⟫ = ⟪x,b⟫ + ⟪y,d⟫ := by
    simp only [PiLp.inner_apply,Fin.sum_univ_add,stack_left,stack_right]
  refine ⟨u,v,?_,fun x y => ?_⟩
  · rw [he,(perm e).symm.norm_map,stack_sq,
      A.norm_map,L.norm_map]
  · rw [he,arrange_apply,LinearIsometryEquiv.inner_map_map,hi,real_inner_smul_right,
      real_inner_smul_right,LinearIsometryEquiv.inner_map_map,LinearIsometryEquiv.inner_map_map,
      mul_add]

theorem normalized (ha : ∀ i, 2 ≤ s.a i) (u : Fin p → ℝ) :
    ∃ z : Space p, ‖z‖^2 ≤ 1/2 * ∑ i, u i^2 ∧
      ∀ x y, (∑ i, u i * encode s x y (Fin.castAdd r i)) = ⟪z,x⟫ := by
  let z : Space p := WithLp.toLp 2 (fun i => (√(s.a i))⁻¹ * u i)
  refine ⟨z,?_,fun x y => ?_⟩
  · rw [EuclideanSpace.real_norm_sq_eq,mul_sum]
    refine sum_le_sum fun i _ => ?_
    change ((√(s.a i))⁻¹ * u i)^2 ≤ _
    rw [mul_pow,inv_pow,sq_sqrt (s.a_pos i).le,one_div]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    simpa only [one_div] using one_div_le_one_div_of_le (by norm_num) (ha i)
  · rw [← (axes p).sum_inner_mul_inner]
    simp only [encode,stack_left,inverseRoot]
    refine sum_congr rfl fun i _ => ?_
    have h := FineRotation.diag_inner (axes p) (fun j => (√(s.a j))⁻¹) i x
    simp only [axes,EuclideanSpace.basisFun_inner,EuclideanSpace.inner_basisFun_real] at h ⊢
    rw [h]
    change _ = (√(s.a i))⁻¹ * u i * x i
    ring

end Six.MeanWindowLow
