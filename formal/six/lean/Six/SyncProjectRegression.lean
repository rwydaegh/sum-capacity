import Six.SyncJoinRegression

/-! A posterior statistic can be replaced by the corresponding input
when testing against a measurement. The test can also use an independent
draw. The equalities concern the prior average, so they include priors
that give zero mass to some letters. -/

noncomputable section
namespace Six.SyncProject

open MeasureTheory ProbabilityTheory Letters Letters.Channel Letters.Entropy
  Letters.InformationDerivative SyncJoin MMSE Real Finset

variable {n : ℕ} {ι : Type} [Fintype ι] (p : Law ι) (U : ι → Space n) (f : ι → ℝ)

local notation "γ" => stdGaussian (Space n)
local notation "γ₂" => Measure.prod (stdGaussian (Space n)) (stdGaussian (Space n))

private theorem atom_zero (y : Space n) (t : ℝ) :
    (∑ j, atom p U j y * ((f j - estimate p U f y) * t)) = 0 := by
  have he := congrArg (fun r : ℝ => Entropy.pdf p U y * r * t) (estimate_centered p U f y)
  simpa only [mul_sum,sum_mul,← mul_assoc,pdf_post,mul_zero,zero_mul] using he

theorem transfer (g : Space n → ℝ)
    (hg : ∀ j, MemLp (fun z => g (U j + z)) 2 γ) :
    (∑ j, p.prob j * ∫ z, estimate p U f (U j + z) * g (U j + z) ∂γ) =
      ∑ j, p.prob j * ∫ z, f j * g (U j + z) ∂γ := by
  have hi (j : ι) : Integrable (fun z =>
      (f j - estimate p U f (U j + z)) * g (U j + z)) γ :=
    ((memLp_const (f j)).sub (estimate_lp p U f j)).integrable_mul (hg j)
  have he := atom_expectation p U (fun j y => (f j - estimate p U f y) * g y) hi
  simp only [atom_zero,integral_zero] at he
  symm
  rw [← sub_eq_zero,← sum_sub_distrib]
  refine Eq.trans ?_ he
  refine sum_congr rfl fun j _ => ?_
  have h₁ : Integrable (fun z => f j * g (U j+z)) γ :=
    (hg j).integrable (by simp) |>.const_mul _
  have h₂ : Integrable (fun z => estimate p U f (U j+z) * g (U j+z)) γ :=
    (estimate_lp p U f j).integrable_mul (hg j)
  rw [← mul_sub]
  simp only [sub_mul,integral_sub h₁ h₂]

theorem transfer_extra (H : Space n → Space n → ℝ)
    (hH : ∀ j, MemLp (fun z => H (U j + z.1) z.2) 2 γ₂) :
    (∑ j, p.prob j * ∫ z, estimate p U f (U j + z.1) * H (U j + z.1) z.2 ∂γ₂) =
      ∑ j, p.prob j * ∫ z, f j * H (U j + z.1) z.2 ∂γ₂ := by
  let k (j : ι) (y : Space n) := ∫ t, (f j - estimate p U f y) * H y t ∂γ
  have hl (j : ι) : MemLp (fun z => estimate p U f (U j + z.1)) 2 γ₂ :=
    (estimate_lp p U f j).comp_fst γ
  have hi (j : ι) : Integrable (fun z =>
      (f j - estimate p U f (U j + z.1)) * H (U j + z.1) z.2) γ₂ :=
    ((memLp_const (f j)).sub (hl j)).integrable_mul (hH j)
  have he : (∑ j, p.prob j * ∫ z, k j (U j+z) ∂γ) = 0 := by
    rw [atom_expectation p U k (fun j => (hi j).integral_prod_left)]
    simp only [k,integral_const_mul,atom_zero,integral_zero]
  symm
  rw [← sub_eq_zero,← sum_sub_distrib]
  refine Eq.trans ?_ he
  refine sum_congr rfl fun j _ => ?_
  have h₁ : Integrable (fun z => f j * H (U j+z.1) z.2) γ₂ :=
    ((hH j).integrable (by simp)).const_mul _
  have h₂ : Integrable (fun z => estimate p U f (U j+z.1) * H (U j+z.1) z.2) γ₂ :=
    (hl j).integrable_mul (hH j)
  rw [← mul_sub]
  refine congrArg (p.prob j * ·) (Eq.trans ?_ (integral_prod _ (hi j)))
  simp only [sub_mul,integral_sub h₁ h₂]

end Six.SyncProject
