import Six.SyncJoinRegression

/-! Adding an independent word increases the posterior variance by
the squared distance between the two posterior means, evaluated with
the same Gaussian noise. The low signed term is the pairing of the
first such difference with the second input itself. -/

noncomputable section
namespace Six.SyncJoin
open MeasureTheory ProbabilityTheory Letters Letters.Channel Letters.Entropy
  Letters.InformationDerivative Letters.ShiftLaw MMSE Real Finset Filter Sync
open scoped RealInnerProductSpace

variable {ι κ : Type} [Fintype ι] [Fintype κ] {n : ℕ}
  (p : Law ι) (q : Law κ) (x : ι → Space n) (z : κ → Space n)
  (f : ι → ℝ) (g : κ → ℝ)

def jointMiss (d : ι × κ → ℝ) :=
  Block.tensor p q (fun a b => miss (mix p q) (sumCenters x z) d (a,b))

theorem joint_inner (d h : ι × κ → ℝ) :
    ⟪jointMiss p q x z d,Block.tensor p q (fun a b => datum n (h (a,b)))⟫ =
      ∫ y, Entropy.pdf (mix p q) (sumCenters x z) y * MMSE.cov (mix p q) (sumCenters x z) d h y := by
  rw [← regression_moment,jointMiss,Block.tensor_inner,Fintype.sum_prod_type]
  simp only [mix,mul_sum,mul_assoc]

theorem joint_norm (d : ι × κ → ℝ) :
    ‖jointMiss p q x z d‖^2 = MMSE.risk (mix p q) (sumCenters x z) d := by
  rw [← regression_energy,← real_inner_self_eq_norm_sq,jointMiss,Block.tensor_inner,
    Fintype.sum_prod_type]
  simp only [mix,mul_sum,mul_assoc,real_inner_self_eq_norm_sq]

theorem fixed_first (b : κ) (d : ι × κ → ℝ) :
    ∑ a, p.prob a * ⟪miss p x f a,fit (mix p q) (sumCenters x z) d (a,b)⟫ = 0 := by
  refine regression p x f _ (fun y => estimate (mix p q) (sumCenters x z) d (y + z b)) ?_
  intro a
  simpa only [sumCenters,add_right_comm (x a) (z b)] using
    fit_ae (mix p q) (sumCenters x z) d (a,b)

theorem fixed_second (a : ι) (d : ι × κ → ℝ) :
    ∑ b, q.prob b * ⟪miss q z g b,fit (mix p q) (sumCenters x z) d (a,b)⟫ = 0 := by
  refine regression q z g _ (fun y => estimate (mix p q) (sumCenters x z) d (x a + y)) ?_
  intro b
  simpa only [sumCenters,add_assoc] using fit_ae (mix p q) (sumCenters x z) d (a,b)

theorem first_orthogonal :
    ⟪Block.first p q (miss p x f),jointMiss p q x z (fun ab => f ab.1)⟫ = MMSE.risk p x f := by
  let d := fun ab : ι × κ => f ab.1
  have he (a : ι) (b : κ) :
      ⟪miss p x f a,miss (mix p q) (sumCenters x z) d (a,b)⟫ =
        ⟪miss p x f a,datum n (f a)⟫ -
        ⟪miss p x f a,fit (mix p q) (sumCenters x z) d (a,b)⟫ :=
    inner_sub_right _ _ _
  rw [Block.first,jointMiss,Block.tensor_inner]
  change (∑ a, p.prob a * ∑ b, q.prob b *
    ⟪miss p x f a,miss (mix p q) (sumCenters x z) d (a,b)⟫) = _
  simp only [he,mul_sub,sum_sub_distrib,← sum_mul,q.total,one_mul]
  have hz : (∑ a, p.prob a * ∑ b, q.prob b *
      ⟪miss p x f a,fit (mix p q) (sumCenters x z) d (a,b)⟫) = 0 := by
    simp only [mul_sum,mul_left_comm (p.prob _) (q.prob _)]
    rw [sum_comm]
    simp only [← mul_sum,fixed_first,mul_zero,sum_const_zero]
  rw [hz,sub_zero]
  exact regression_moment p x f f

theorem second_orthogonal :
    ⟪Block.second p q (miss q z g),jointMiss p q x z (fun ab => g ab.2)⟫ = MMSE.risk q z g := by
  let d := fun ab : ι × κ => g ab.2
  have he (a : ι) (b : κ) :
      ⟪miss q z g b,miss (mix p q) (sumCenters x z) d (a,b)⟫ =
        ⟪miss q z g b,datum n (g b)⟫ -
        ⟪miss q z g b,fit (mix p q) (sumCenters x z) d (a,b)⟫ :=
    inner_sub_right _ _ _
  rw [Block.second,jointMiss,Block.tensor_inner]
  change (∑ a, p.prob a * ∑ b, q.prob b *
    ⟪miss q z g b,miss (mix p q) (sumCenters x z) d (a,b)⟫) = _
  simp only [he,mul_sub,sum_sub_distrib,fixed_second,sub_zero,← sum_mul,p.total,one_mul]
  exact regression_moment q z g g

def differenceX := Block.first p q (miss p x f) - jointMiss p q x z (fun ab => f ab.1)

def differenceZ := Block.second p q (miss q z g) - jointMiss p q x z (fun ab => g ab.2)

theorem differenceX_sq :
    ‖differenceX p q x z f‖^2 =
      MMSE.risk (mix p q) (sumCenters x z) (fun ab => f ab.1) - MMSE.risk p x f := by
  rw [differenceX,norm_sub_sq_real,first_orthogonal,joint_norm,Block.first_norm,regression_energy]
  ring

theorem differenceZ_sq :
    ‖differenceZ p q x z g‖^2 =
      MMSE.risk (mix p q) (sumCenters x z) (fun ab => g ab.2) - MMSE.risk q z g := by
  rw [differenceZ,norm_sub_sq_real,second_orthogonal,joint_norm,Block.second_norm,regression_energy]
  ring

theorem differenceX_signed :
    ⟪differenceX p q x z f,Block.second p q (fun b => datum n (g b))⟫ =
      -(∫ y, Entropy.pdf (mix p q) (sumCenters x z) y *
        MMSE.cov (mix p q) (sumCenters x z) (fun ab => f ab.1) (fun ab => g ab.2) y) := by
  have he (b : κ) : ∑ a, p.prob a * ⟪miss p x f a,datum n (g b)⟫ = 0 :=
    regression p x f (fun _ => datum n (g b)) (fun _ => g b) (fun _ => datum_ae _ _)
  rw [differenceX,inner_sub_left,Block.first,Block.second,Block.tensor_inner,
    ← joint_inner p q x z (fun ab => f ab.1) (fun ab => g ab.2)]
  have hu : (∑ a, p.prob a * ∑ b, q.prob b * ⟪miss p x f a,datum n (g b)⟫) = 0 := by
    simp only [mul_sum,mul_left_comm (p.prob _) (q.prob _)]
    rw [sum_comm]
    simp only [← mul_sum,he,mul_zero,sum_const_zero]
  rw [hu,zero_sub]

theorem datum_norm (n : ℕ) (u : ℝ) : ‖datum n u‖^2 = u^2 := by
  rw [noise_norm _ (datum_ae n u),integral_const,probReal_univ,one_smul]

theorem signed_cauchy :
    (∫ y, Entropy.pdf (mix p q) (sumCenters x z) y *
      MMSE.cov (mix p q) (sumCenters x z) (fun ab => f ab.1) (fun ab => g ab.2) y)^2 ≤
      ‖differenceX p q x z f‖^2 * ∑ b, q.prob b * (g b)^2 := by
  have h := abs_real_inner_le_norm (differenceX p q x z f)
    (Block.second p q (fun b => datum n (g b)))
  have ht := pow_le_pow_left₀ (abs_nonneg _) h 2
  simpa only [sq_abs,differenceX_signed,neg_sq,mul_pow,Block.second_norm,datum_norm] using ht

end Six.SyncJoin
