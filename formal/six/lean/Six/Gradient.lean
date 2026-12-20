import Six.GradientStep
import Six.GradientLimit

/-!
# Second-order Gaussian Poincaré inequality

A finite rotation estimate and its infinitesimal limit give the sharp
coefficient two off the linear subspace. Applying the same inequality
after arbitrary linear shifts identifies the mean gradient. This keeps
the individual linear coefficients when the energy has unequal weights.
-/

noncomputable section
namespace Six.Gradient

open MeasureTheory ProbabilityTheory Filter Real
open scoped RealInnerProductSpace Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {f : E → ℝ} {G : E → E} {C : ℝ}

local notation "γ" => stdGaussian E

/-- Gaussian Poincaré with the linear contribution separated. -/
theorem poincare (hf : MemLp f 2 γ) (h0 : (∫ x, f x ∂γ) = 0)
    (hd : ∀ x, HasGradientAt f (G x) x) (hG : Measurable G) (hb : ∀ x, ‖G x‖ ≤ C) :
    2 * (∫ x, f x ^ 2 ∂γ) - ‖linear f‖ ^ 2 ≤ ∫ x, ‖G x‖ ^ 2 ∂γ := by
  apply ge_of_tendsto (GradientLimit.cost hd hG hb)
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
  exact step hf h0 ht.1 ht.2

theorem gradient_mem (hG : Measurable G) (hb : ∀ x, ‖G x‖ ≤ C) : MemLp G 2 γ :=
  MemLp.of_bound hG.aestronglyMeasurable C (ae_of_all _ hb)

private theorem gradient_shift (hG : Measurable G) (hb : ∀ x, ‖G x‖ ≤ C) (a : E) :
    (∫ x, ‖G x - a‖ ^ 2 ∂γ) =
      (∫ x, ‖G x‖ ^ 2 ∂γ) - 2 * (∫ x, ⟪a,G x⟫ ∂γ) + ‖a‖ ^ 2 := by
  have hg := gradient_mem hG hb
  have hi : Integrable (fun x => ‖G x‖ ^ 2) γ := hg.norm.integrable_sq
  have hj : Integrable (fun x => 2 * ⟪a,G x⟫) γ :=
    ((hg.const_inner a).integrable (by simp)).const_mul _
  have hs : Integrable (fun x => ‖G x‖ ^ 2 - 2 * ⟪a,G x⟫) γ := hi.sub hj
  simp_rw [norm_sub_sq_real, real_inner_comm a]
  rw [integral_add hs (integrable_const _), integral_sub hi hj, integral_const_mul,
    integral_const, probReal_univ, one_smul]

private theorem shift_le (hf : MemLp f 2 γ) (h0 : (∫ x, f x ∂γ) = 0)
    (hd : ∀ x, HasGradientAt f (G x) x) (hG : Measurable G) (hb : ∀ x, ‖G x‖ ≤ C)
    (a : E) :
    2 * ((∫ x, ⟪a,G x⟫ ∂γ) - ⟪a,linear f⟫) ≤
      (∫ x, ‖G x‖ ^ 2 ∂γ) - 2 * (∫ x, f x ^ 2 ∂γ) + ‖linear f‖ ^ 2 := by
  let g := fun x => f x - ⟪a,x⟫
  have ha (b : E) : MemLp (fun x => ⟪b,x⟫) 2 γ := IsGaussian.memLp_two_id.const_inner b
  have hg : MemLp g 2 γ := hf.sub (ha a)
  have hz : (∫ x, g x ∂γ) = 0 := by
    have hi : Integrable (fun x : E => x) γ := IsGaussian.integrable_id
    unfold g
    rw [integral_sub (hf.integrable (by simp)) ((ha a).integrable (by simp)), h0,
      integral_inner hi, integral_id_stdGaussian, inner_zero_right, sub_zero]
  have hgrad (x : E) : HasGradientAt g (G x - a) x := by
    change HasFDerivAt g (innerSL ℝ (G x - a)) x
    rw [map_sub]
    exact (hd x).hasFDerivAt.sub (innerSL ℝ a).hasFDerivAt
  have he : linear g = linear f - a := by
    apply ext_inner_left ℝ
    intro b
    rw [← linear_inner hg, inner_sub_right, ← linear_inner hf]
    unfold g
    simp_rw [sub_mul]
    erw [integral_sub (hf.integrable_mul (ha b)) ((ha a).integrable_mul (ha b)),
      lin_lin a b, real_inner_comm a b]
    rfl
  have hs : (∫ x, g x ^ 2 ∂γ) =
      (∫ x, f x ^ 2 ∂γ) - 2 * ⟪a,linear f⟫ + ‖a‖ ^ 2 := by
    have hm : Integrable (fun x => 2 * (f x * ⟪a,x⟫)) γ :=
      (hf.integrable_mul (ha a)).const_mul 2
    have hh : Integrable (fun x => f x ^ 2 - 2 * (f x * ⟪a,x⟫)) γ := hf.integrable_sq.sub hm
    have hu := lin_lin a a
    rw [real_inner_self_eq_norm_sq] at hu
    simp_rw [← sq] at hu
    unfold g
    simp_rw [sub_sq, mul_assoc]
    rw [integral_add hh (ha a).integrable_sq, integral_sub hf.integrable_sq hm,
      integral_const_mul, linear_inner hf, hu]
  have h := poincare hg hz hgrad (hG.sub measurable_const) (C := C + ‖a‖)
    (fun x => (norm_sub_le _ _).trans (add_le_add (hb x) le_rfl))
  rw [he, hs, gradient_shift hG hb, norm_sub_sq_real, real_inner_comm a] at h
  linarith only [h]

/-- Gaussian integration by parts obtained by testing all linear shifts. -/
theorem stein (hf : MemLp f 2 γ) (h0 : (∫ x, f x ∂γ) = 0)
    (hd : ∀ x, HasGradientAt f (G x) x) (hG : Measurable G) (hb : ∀ x, ‖G x‖ ≤ C)
    (a : E) : (∫ x, ⟪a,G x⟫ ∂γ) = ⟪a,linear f⟫ := by
  let d := (∫ x, ⟪a,G x⟫ ∂γ) - ⟪a,linear f⟫
  let M := (∫ x, ‖G x‖ ^ 2 ∂γ) - 2 * (∫ x, f x ^ 2 ∂γ) + ‖linear f‖ ^ 2
  rw [← sub_eq_zero]
  change d = 0
  by_contra hn
  let t := (M+1) / d
  have hu := shift_le hf h0 hd hG hb (t • a)
  simp_rw [real_inner_smul_left, integral_const_mul, ← mul_sub] at hu
  change 2 * (t * d) ≤ M at hu
  rw [show t * d = M + 1 from div_mul_cancel₀ _ hn] at hu
  have hn' : 0 ≤ M := by unfold M; linarith only [poincare hf h0 hd hG hb]
  linarith only [hu, hn']

end Six.Gradient
