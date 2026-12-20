import Six.SyncJoinClocks

/-! Integrated orthogonality using only measurability of scalar
squared norms. In particular no measurability assumption on a
choice of principal axes at different approximation indices enters
the statement. -/

noncomputable section
namespace Six.SyncJoin
open MeasureTheory ProbabilityTheory Real Filter SyncSeparation
open scoped RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {R Y Q P : ℝ → E}

omit [InnerProductSpace ℝ E] in
private theorem norm_lp {U : ℝ → E} (h : IntegrableOn (fun w => ‖U w‖^2) J) :
    MemLp (fun w => ‖U w‖) 2 (volume.restrict J) := by
  have hm := h.aemeasurable.sqrt
  simp only [sqrt_sq (norm_nonneg _)] at hm
  exact (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr h

private theorem lin_pair {f g : ℝ → ℝ} (hf : MemLp f 2 (volume.restrict J))
    (hg : MemLp g 2 (volume.restrict J)) :
    ⟪hf.toLp f,hg.toLp g⟫ = ∫ w in J, f w * g w := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp,hg.coeFn_toLp] with w hx hy
  rw [hx,hy,Real.inner_apply,mul_comm]

omit [InnerProductSpace ℝ E] in
theorem norm_pair {U V : ℝ → E}
    (hu : IntegrableOn (fun w => ‖U w‖^2) J) (hv : IntegrableOn (fun w => ‖V w‖^2) J)
    {A B C : ℝ} (hc : 0 ≤ C) (ha : (∫ w in J, ‖U w‖^2) ≤ A)
    (hb : (∫ w in J, ‖V w‖^2) ≤ C^2 * B) :
    (∫ w in J, ‖U w‖ * ‖V w‖) ≤ C * √(A*B) := by
  let f := norm_lp hu
  let g := norm_lp hv
  have hx : ‖f.toLp _‖^2 ≤ A := by
    rw [← real_inner_self_eq_norm_sq,lin_pair f f]
    simpa only [sq] using ha
  have hy : ‖g.toLp _‖^2 ≤ C^2*B := by
    rw [← real_inner_self_eq_norm_sq,lin_pair g g]
    simpa only [sq] using hb
  rw [← lin_pair f g]
  refine (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans ?_)
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow]
  have hz := mul_le_mul hx hy (sq_nonneg _) ((sq_nonneg _).trans hx)
  have hs : A*B ≤ (√(A*B))^2 := by
    rcases le_total 0 (A*B) with h | h
    · exact (sq_sqrt h).symm.le
    · exact h.trans (sq_nonneg _)
  linarith only [hz,mul_le_mul_of_nonneg_left hs (sq_nonneg C)]

theorem pair_integral {A B D L C : ℝ}
    (hr : IntegrableOn (fun w => ‖R w‖^2) J)
    (hy : IntegrableOn (fun w => ‖Y w - Q w‖^2) J)
    (hp : IntegrableOn (fun w => ‖P w‖^2) J)
    (hq : IntegrableOn (fun w => ‖Q w‖^2) J)
    (hη : (∫ w in J, ‖R w‖^2) = A)
    (he : ∀ w ∈ J, ⟪R w,Y w⟫ = ‖R w‖^2)
    (ho : ∀ w ∈ J, ⟪R w,Q w⟫ = ⟪P w,Q w⟫)
    (hC : 0 ≤ C)
    (hs : (∫ w in J, ‖Y w - Q w‖^2) ≤ C^2*B)
    (hd : (∫ w in J, ‖P w‖^2) ≤ D) (hl : (∫ w in J, ‖Q w‖^2) ≤ C^2*L) :
    A ≤ C * (√(A*B) + √(D*L)) := by
  have hi : IntegrableOn (fun w => ‖R w‖ * ‖Y w - Q w‖) J := (norm_lp hr).integrable_mul (norm_lp (U := fun w => Y w - Q w) hy)
  have hj : IntegrableOn (fun w => ‖P w‖ * ‖Q w‖) J := (norm_lp hp).integrable_mul (norm_lp hq)
  have hu : (∫ w in J, ‖R w‖^2) ≤
      ∫ w in J, ‖R w‖ * ‖Y w - Q w‖ + ‖P w‖ * ‖Q w‖ := by
    refine setIntegral_mono_on hr (hi.add hj) measurableSet_Icc ?_
    intro w hw
    have hh := (le_abs_self _).trans (abs_real_inner_le_norm (R w) (Y w - Q w))
    rw [inner_sub_right,he w hw,ho w hw] at hh
    exact (sub_le_iff_le_add.mp hh).trans (add_le_add le_rfl
      ((le_abs_self _).trans (abs_real_inner_le_norm _ _)))
  rw [integral_add hi hj,hη] at hu
  rw [mul_add]
  exact hu.trans (add_le_add (norm_pair (V := fun w => Y w - Q w) hr hy hC hη.le hs)
    (norm_pair hp hq hC hd hl))

end Six.SyncJoin
