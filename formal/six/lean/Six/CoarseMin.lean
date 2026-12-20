import Six.Bayes
import Six.LabelOptimal
import Six.CoarseTilt

/-! A finite alphabet of reproduction points suffices. We minimize mutual
information plus a multiple of distortion, including boundary kernels. -/

noncomputable section
namespace Six.Label
open Letters Letters.Entropy Finset Real
open Letters.FiniteLabels (laws)
open scoped RealInnerProductSpace
variable {ι α β : Type} [Fintype ι] [Fintype α] [Fintype β]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

omit [InnerProductSpace ℝ E] in
/-- Minimize over all stochastic matrices with the same reproduction alphabet. -/
theorem exists_risk_min (p : Law ι) (x : ι → E) (m : α → E) (q : Law α) :
    ∃ k : ι → Law α, ∀ k' : ι → Law α,
      mutualInfo p k + risk p x m k / 8 ≤ mutualInfo p k' + risk p x m k' / 8 := by
  let : CompactSpace (laws α) := isCompact_iff_compactSpace.mp (compact_laws _)
  let mat (u : ι → laws α) (i : ι) : Law α :=
    ⟨(u i).val, (u i).property.1, (u i).property.2⟩
  let obj := fun u : ι → laws α => mutualInfo p (mat u) + risk p x m (mat u) / 8
  have entry (i : ι) (a : α) : Continuous (fun u : ι → laws α => (mat u i).prob a) :=
    (continuous_apply a).comp (continuous_subtype_val.comp (continuous_apply i))
  have hc : Continuous obj := by
    unfold obj mutualInfo risk disc
    apply Continuous.add
    · refine continuous_const.mul (Continuous.sub ?_ ?_)
      · refine continuous_finsetSum _ fun a _ => continuous_negMulLog.comp ?_
        exact continuous_finsetSum _ fun i _ => continuous_const.mul (entry i a)
      · refine continuous_finsetSum _ fun i _ => continuous_const.mul ?_
        exact continuous_finsetSum _ fun a _ => continuous_negMulLog.comp (entry i a)
    · refine Continuous.div_const (continuous_finsetSum _ fun i _ => continuous_const.mul ?_) _
      exact continuous_finsetSum _ fun a _ => (entry i a).mul continuous_const
  have hn : (Set.univ : Set (ι → laws α)).Nonempty :=
    ⟨fun _ => ⟨q.prob, q.nonneg, q.total⟩, Set.mem_univ _⟩
  obtain ⟨u, _, hu⟩ := isCompact_univ.exists_isMinOn hn hc.continuousOn
  refine ⟨mat u, fun k' => ?_⟩
  let v : ι → laws α := fun i => ⟨(k' i).prob, (k' i).nonneg, (k' i).total⟩
  have he : mat v = k' := by funext i; rfl
  rw [← he]
  exact hu (Set.mem_univ v)

/-- Conditional means minimize expected squared error. -/
theorem mean_cost_le (p : Law ι) (x : ι → E) (z : E) :
    (∑ i, p.prob i * ‖x i - ∑ j, p.prob j • x j‖^2) ≤
      ∑ i, p.prob i * ‖x i - z‖^2 := by
  let m := ∑ j, p.prob j • x j
  have cent : ∑ i, p.prob i • (x i - m) = 0 := by
    simp only [smul_sub, sum_sub_distrib, ← sum_smul, p.total, one_smul, m, sub_self]
  have h (i : ι) : ‖x i - z‖^2 =
      ‖x i - m‖^2 - 2*⟪x i - m, z - m⟫ + ‖z - m‖^2 := by
    rw [← norm_sub_sq_real, sub_sub_sub_cancel_right]
  have inner0 : ∑ i, p.prob i * ⟪x i - m, z - m⟫ = 0 := by
    simp_rw [← real_inner_smul_left, ← sum_inner, cent, inner_zero_left]
  simp_rw [h]
  simp only [mul_add, mul_sub, mul_left_comm (p.prob _) 2, sum_add_distrib, sum_sub_distrib,
    ← mul_sum, inner0, ← sum_mul, p.total, one_mul, mul_zero, sub_zero]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem spread_le_risk (p : Law ι) (x : ι → E) (m : α → E) (k : ι → Law α) :
    spread (reverse p k) x ≤ risk p x m k := by
  unfold risk spread
  rw [← reverse_sum p k (fun i a => ‖x i - m a‖^2)]
  exact sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
    (mean_cost_le _ x (m a)) ((reverse p k).weight.nonneg a)

theorem forward_risk {p : Law ι} (s : Split p α) (x : ι → E) :
    risk p x (classMean s x) s.forward = spread s x :=
  s.forward_sum (fun i a => ‖x i - classMean s x a‖ ^ 2)

end Six.Label
