import Letters.MehlerError
import Letters.Chaos
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Gaussian correlations after removing the constant and linear terms

The independent Gaussian pair gives a product probability space. On that
space, the first two terms of the Mehler kernel have zero pairing with
the product of the two residuals. Cauchy–Schwarz bounds the rest.
-/

noncomputable section
namespace Letters.Mehler

open MeasureTheory ProbabilityTheory Filter
open scoped RealInnerProductSpace Topology

section Pairing

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {u v : Ω → ℝ}

private theorem toLp_inner (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) :
    ⟪hu.toLp u, hv.toLp v⟫ = ∫ x, u x * v x ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hu.coeFn_toLp, hv.coeFn_toLp] with x hx hy
  rw [hx, hy, Real.inner_apply]

private theorem residual_cs (hu : MemLp u 2 μ) (hv : MemLp v 2 μ)
    {C t : ℝ} (hC : 0 ≤ C) (h : (∫ x, u x ^ 2 ∂μ) ≤ C * t ^ 4) :
    |∫ x, u x * v x ∂μ| ≤ Real.sqrt C * ‖hv.toLp v‖ * t ^ 2 := by
  have hn : ‖hu.toLp u‖ ≤ Real.sqrt C * t ^ 2 := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [← real_inner_self_eq_norm_sq, toLp_inner, mul_pow, Real.sq_sqrt hC, ← pow_mul]
    simpa only [sq] using h
  rw [← toLp_inner hu hv]
  exact (abs_real_inner_le_norm _ _).trans
    ((mul_le_mul_of_nonneg_right hn (norm_nonneg _)).trans_eq (by ring))

private theorem product_memLp [IsProbabilityMeasure μ] (hu : MemLp u 2 μ) :
    MemLp (fun p : Ω × Ω => u p.1 * u p.2) 2 (μ.prod μ) := by
  refine (memLp_two_iff_integrable_sq
    ((hu.comp_fst μ).aestronglyMeasurable.mul (hu.comp_snd μ).aestronglyMeasurable)).mpr ?_
  change Integrable (fun p : Ω × Ω => (u p.1 * u p.2) ^ 2) (μ.prod μ)
  simp_rw [mul_pow]
  exact hu.integrable_sq.mul_prod hu.integrable_sq

end Pairing

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {g : E → ℝ}

local notation "γ" => stdGaussian E
local notation "γ₂" => Measure.prod (stdGaussian E) (stdGaussian E)

private theorem linear_integrable (hg : MemLp g 2 γ) :
    Integrable (fun p : E × E => ⟪p.1, p.2⟫ * (g p.1 * g p.2)) γ₂ := by
  have hi : MemLp (fun p : E × E => ⟪p.1, p.2⟫) 2 γ₂ :=
    (product_memLp (IsGaussian.memLp_two_id (μ := γ)).norm).mono'
      (f := fun p : E × E => ⟪p.1, p.2⟫) (by fun_prop)
      (ae_of_all _ fun p => norm_inner_le_norm _ _)
  exact hi.integrable_mul (product_memLp hg)

private theorem linear_zero (hg : MemLp g 2 γ)
    (h1 : ∀ y : E, (∫ x, g x * ⟪x, y⟫ ∂γ) = 0) :
    (∫ p : E × E, ⟪p.1, p.2⟫ * (g p.1 * g p.2) ∂γ₂) = 0 := by
  rw [integral_prod_symm _ (linear_integrable hg)]
  have he (x y : E) : ⟪x, y⟫ * (g x * g y) = g x * ⟪x, y⟫ * g y := by ring
  simp only [he, integral_mul_const, h1, zero_mul, integral_zero]

/-- At fixed correlation, only the part of the kernel left after the
linear term contributes to the correlation of the residuals. -/
theorem residual_eq (hg : MemLp g 2 γ) (h0 : (∫ x, g x ∂γ) = 0)
    (h1 : ∀ y : E, (∫ x, g x * ⟪x, y⟫ ∂γ) = 0) {t : ℝ} (ht : 0 < t) (ht1 : t < 1)
    (hr : MemLp (fun p : E × E => K t p.1 p.2 - 1 - t * ⟪p.1, p.2⟫) 2 γ₂) :
    (∫ p : E × E, g p.1 * g (t • p.1 + Real.sqrt (1 - t ^ 2) • p.2) ∂γ₂) =
      ∫ p : E × E, (K t p.1 p.2 - 1 - t * ⟪p.1, p.2⟫) * (g p.1 * g p.2) ∂γ₂ := by
  have hp := product_memLp hg
  refine (integral_eq_ae ht ht1 hp.aestronglyMeasurable).trans ?_
  have hi : Integrable (fun p : E × E =>
      (K t p.1 p.2 - 1 - t * ⟪p.1, p.2⟫) * (g p.1 * g p.2)) γ₂ := hr.integrable_mul hp
  have hl := (linear_integrable hg).const_mul t
  calc
    _ = ∫ p : E × E, ((K t p.1 p.2 - 1 - t * ⟪p.1, p.2⟫) * (g p.1 * g p.2)
          + t * (⟪p.1, p.2⟫ * (g p.1 * g p.2))) + g p.1 * g p.2 ∂γ₂ := by
        apply integral_congr_ae
        exact ae_of_all _ fun p => by ring
    _ = _ := by
      rw [integral_add (hi.fun_add hl) (hp.integrable (by simp)), integral_add hi hl,
        integral_const_mul, linear_zero hg h1, integral_prod_mul, h0]
      ring

/-- The diagonal correlation of a centered residual orthogonal to the
linear functions vanishes at least quadratically at the origin. -/
theorem residual_bound (hg : MemLp g 2 γ) (h0 : (∫ x, g x ∂γ) = 0)
    (h1 : ∀ y : E, (∫ x, g x * ⟪x, y⟫ ∂γ) = 0) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ t : ℝ in 𝓝[>] 0,
      |∫ p : E × E, g p.1 * g (t • p.1 + Real.sqrt (1 - t ^ 2) • p.2) ∂γ₂| ≤ B * t ^ 2 := by
  obtain ⟨C, hC, h⟩ := mehler_error E
  have hp := product_memLp hg
  refine ⟨Real.sqrt C * ‖hp.toLp _‖, by positivity, ?_⟩
  filter_upwards [h, self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (zero_lt_one : (0 : ℝ) < 1))] with t he ht ht1
  have hc : Continuous (fun p : E × E => K t p.1 p.2 - 1 - t * ⟪p.1, p.2⟫) :=
    ((continuous_K t).sub continuous_const).sub (by fun_prop)
  have hr := (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).mpr he.1
  rw [residual_eq hg h0 h1 ht ht1 hr]
  exact residual_cs hr hp hC he.2

/-- It suffices to check the linear orthogonality on any orthonormal basis. -/
theorem orthogonal_of_basis {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (hg : MemLp g 2 γ) (h1 : ∀ i, (∫ x, g x * ⟪x, b i⟫ ∂γ) = 0) (y : E) :
    (∫ x, g x * ⟪x, y⟫ ∂γ) = 0 := by
  have he (x : E) : g x * ⟪x, y⟫ = ∑ i, g x * ⟪x, b i⟫ * ⟪b i, y⟫ := by
    rw [← b.sum_inner_mul_inner x y, Finset.mul_sum]
    simp only [mul_assoc]
  have hi (i : ι) : Integrable (fun x => g x * ⟪x, b i⟫ * ⟪b i, y⟫) γ :=
    (hg.integrable_mul (IsGaussian.memLp_two_id.inner_const (𝕜 := ℝ) (b i))).mul_const _
  simp_rw [he]
  rw [integral_finsetSum _ (fun i _ => hi i)]
  simp only [integral_mul_const, h1, zero_mul, Finset.sum_const_zero]

/-- Sharp scalar contraction for any positive correlation less than one.
Only the second function must be orthogonal to constants and linear functions. -/
theorem contraction {f : E → ℝ} (hf : MemLp f 2 γ) (hg : MemLp g 2 γ)
    (h0 : (∫ x, g x ∂γ) = 0) (h1 : ∀ y : E, (∫ x, g x * ⟪x, y⟫ ∂γ) = 0)
    {t : ℝ} (ht : 0 < t) (ht1 : t < 1) :
    |∫ p : E × E, f p.1 * g (t • p.1 + Real.sqrt (1 - t ^ 2) • p.2) ∂γ₂| ≤
      t ^ 2 * Real.sqrt (∫ x, f x ^ 2 ∂γ) * Real.sqrt (∫ x, g x ^ 2 ∂γ) :=
  Chaos.contraction hf hg (residual_bound hg h0 h1) ht ht1

section Vector

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

private theorem integrable_pair {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {u v : Ω → F} (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) :
    Integrable (fun x => ⟪u x, v x⟫) μ :=
  (hu.norm.integrable_mul hv.norm).mono'
    (hu.aestronglyMeasurable.inner hv.aestronglyMeasurable)
    (ae_of_all _ fun _ => norm_inner_le_norm _ _)

private theorem integral_coords {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {u v : Ω → F} {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ F)
    (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) :
    (∫ x, ⟪u x, v x⟫ ∂μ) = ∑ i, ∫ x, ⟪b i, u x⟫ * ⟪b i, v x⟫ ∂μ := by
  have he (x : Ω) : ⟪u x, v x⟫ = ∑ i, ⟪b i, u x⟫ * ⟪b i, v x⟫ := by
    rw [← b.sum_inner_mul_inner (u x) (v x)]
    exact Finset.sum_congr rfl fun i _ => by rw [real_inner_comm (u x)]
  simp_rw [he]
  refine integral_finsetSum _ (fun i _ => ?_)
  exact (hu.const_inner (b i)).integrable_mul (hv.const_inner (b i))

private theorem sum_energy {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {u : Ω → F} {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ F)
    (hu : MemLp u 2 μ) :
    (∑ i, ∫ x, ⟪b i, u x⟫ ^ 2 ∂μ) = ∫ x, ‖u x‖ ^ 2 ∂μ := by
  simpa only [real_inner_self_eq_norm_sq, sq] using (integral_coords b hu hu).symm

variable [FiniteDimensional ℝ F] {f h : E → F} {t : ℝ}

/-- The sharp factor also holds for vector-valued residuals. Summing the
coordinate estimates does not introduce a dimension factor. -/
theorem vector_contraction (hf : MemLp f 2 γ) (hh : MemLp h 2 γ)
    (h0 : (∫ x, h x ∂γ) = 0)
    (h1 : ∀ u : F, ∀ y : E, (∫ x, ⟪u, h x⟫ * ⟪x, y⟫ ∂γ) = 0)
    (ht : 0 < t) (ht1 : t < 1) :
    |∫ p : E × E, ⟪f p.1, h (t • p.1 + Real.sqrt (1 - t ^ 2) • p.2)⟫ ∂γ₂| ≤
      t ^ 2 * Real.sqrt (∫ x, ‖f x‖ ^ 2 ∂γ) * Real.sqrt (∫ x, ‖h x‖ ^ 2 ∂γ) := by
  let b := stdOrthonormalBasis ℝ F
  have hf' : MemLp (fun p : E × E => f p.1) 2 γ₂ := hf.comp_fst γ
  have hh' : MemLp (fun p : E × E => h (t • p.1 + Real.sqrt (1 - t ^ 2) • p.2)) 2 γ₂ :=
    hh.comp_measurePreserving (Chaos.mix_stdGaussian ht ht1)
  have hz (u : F) : (∫ x, ⟪u, h x⟫ ∂γ) = 0 := by
    rw [integral_inner (hh.integrable (by simp)), h0, inner_zero_right]
  let A (i : Fin (Module.finrank ℝ F)) := ∫ x, ⟪b i, f x⟫ ^ 2 ∂γ
  let B (i : Fin (Module.finrank ℝ F)) := ∫ x, ⟪b i, h x⟫ ^ 2 ∂γ
  have hA (i) : 0 ≤ A i := integral_nonneg (fun _ => sq_nonneg _)
  have hB (i) : 0 ≤ B i := integral_nonneg (fun _ => sq_nonneg _)
  rw [integral_coords b hf' hh']
  calc
    _ ≤ ∑ i, t ^ 2 * (Real.sqrt (A i) * Real.sqrt (B i)) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [← mul_assoc]
      exact contraction (hf.const_inner (b i)) (hh.const_inner (b i))
        (hz (b i)) (h1 (b i)) ht ht1
    _ ≤ t ^ 2 * (Real.sqrt (∑ i, A i) * Real.sqrt (∑ i, B i)) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (Real.sum_sqrt_mul_sqrt_le _ hA hB) (sq_nonneg _)
    _ = _ := by
      unfold A B
      rw [sum_energy b hf, sum_energy b hh, mul_assoc]

end Vector

section Scores

variable {f h : E → E} {M N : E →L[ℝ] E} {t : ℝ}

/-- The ordinary trace, before normalizing by the block length. -/
def tr (M : E →L[ℝ] E) : ℝ := LinearMap.trace ℝ E M.toLinearMap

/-- Moments of the conditional mean of a score given its Gaussian noise.
Conditioning can decrease the second moment, hence the inequality. -/
structure ScoreData (f : E → E) (M : E →L[ℝ] E) : Prop where
  mem : MemLp f 2 γ
  centered : (∫ x, f x ∂γ) = 0
  symmetric : M.IsSymmetric
  first : ∀ u v : E, (∫ x, ⟪u, f x⟫ * ⟪x, v⟫ ∂γ) = ⟪u, M v⟫
  energy : (∫ x, ‖f x‖ ^ 2 ∂γ) ≤ tr M

private theorem linear_mem (M : E →L[ℝ] E) : MemLp M 2 γ :=
  IsGaussian.memLp_two_id.continuousLinearMap_comp M

private theorem linear_mean (M : E →L[ℝ] E) : (∫ x, M x ∂γ) = 0 := by
  rw [M.integral_comp_id_comm IsGaussian.integrable_id, integral_id_stdGaussian, map_zero]

private theorem linear_first (hM : M.IsSymmetric) (u v : E) :
    (∫ x, ⟪u, M x⟫ * ⟪x, v⟫ ∂γ) = ⟪u, M v⟫ := by
  have hc := congrArg (fun A : E →L[ℝ] E →L[ℝ] ℝ => A (M u) v)
    (covarianceBilin_stdGaussian (E := E))
  change covarianceBilin γ (M u) v = innerSL ℝ (M u) v at hc
  rw [covarianceBilin_apply IsGaussian.memLp_two_id, innerSL_apply_apply] at hc
  simp only [id_eq, integral_id_stdGaussian, sub_zero] at hc
  rw [← hM.apply_clm u v, ← hc]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by simp only [← hM.apply_clm u x, real_inner_comm v x]

private theorem first_trace (hf : MemLp f 2 γ) (hN : N.IsSymmetric)
    (hm : ∀ u v : E, (∫ x, ⟪u, f x⟫ * ⟪x, v⟫ ∂γ) = ⟪u, M v⟫) :
    (∫ x, ⟪f x, N x⟫ ∂γ) = tr (M * N) := by
  let b := stdOrthonormalBasis ℝ E
  rw [integral_coords b hf (linear_mem N), tr, LinearMap.trace_eq_sum_inner _ b]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he (x : E) : ⟪b i, N x⟫ = ⟪x, N (b i)⟫ := by
    rw [← hN.apply_clm, real_inner_comm]
  simp_rw [he]
  exact hm (b i) (N (b i))

theorem ScoreData.residual_mem (hf : ScoreData f M) :
    MemLp (fun x => f x - M x) 2 γ := hf.mem.sub (linear_mem M)

theorem ScoreData.residual_centered (hf : ScoreData f M) :
    (∫ x, f x - M x ∂γ) = 0 := by
  rw [integral_sub (hf.mem.integrable (by simp)) ((linear_mem M).integrable (by simp)),
    hf.centered, linear_mean, sub_zero]

theorem ScoreData.residual_orthogonal (hf : ScoreData f M) (u v : E) :
    (∫ x, ⟪u, f x - M x⟫ * ⟪x, v⟫ ∂γ) = 0 := by
  have hi {k : E → E} (hk : MemLp k 2 γ) :
      Integrable (fun x => ⟪u, k x⟫ * ⟪x, v⟫) γ :=
    (hk.const_inner u).integrable_mul (IsGaussian.memLp_two_id.inner_const v)
  simp_rw [inner_sub_right, sub_mul]
  rw [integral_sub (hi hf.mem) (hi (linear_mem M)), hf.first, linear_first hf.symmetric, sub_self]

/-- Energy left after taking out the linear projection. -/
theorem ScoreData.residual_energy (hf : ScoreData f M) :
    (∫ x, ‖f x - M x‖ ^ 2 ∂γ) ≤ tr M - tr (M * M) := by
  have hm := linear_mem M
  have hi := (memLp_two_iff_integrable_sq_norm hf.mem.aestronglyMeasurable).mp hf.mem
  have hj := (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm
  have hc := (integrable_pair hf.mem hm).const_mul 2
  have hs : (∫ x, ‖M x‖ ^ 2 ∂γ) = tr (M * M) := by
    simpa only [real_inner_self_eq_norm_sq] using
      first_trace hm hf.symmetric (linear_first hf.symmetric)
  simp_rw [norm_sub_sq_real]
  have hsub : Integrable (fun x => ‖f x‖ ^ 2 - 2 * ⟪f x, M x⟫) γ := hi.sub hc
  rw [integral_add hsub hj, integral_sub hi hc, integral_const_mul,
    first_trace hf.mem hf.symmetric hf.first, hs]
  linarith only [hf.energy]

private theorem mixed_linear (hf : MemLp f 2 γ) (N : E →L[ℝ] E)
    (ht : 0 < t) (ht1 : t < 1) :
    (∫ p : E × E, ⟪f p.1, N (t • p.1 + Real.sqrt (1 - t ^ 2) • p.2)⟫ ∂γ₂) =
      t * ∫ x, ⟪f x, N x⟫ ∂γ := by
  have hY : MemLp (fun p : E × E => N (t • p.1 + Real.sqrt (1 - t ^ 2) • p.2)) 2 γ₂ :=
    (linear_mem N).comp_measurePreserving (Chaos.mix_stdGaussian ht ht1)
  have hX : MemLp (fun p : E × E => f p.1) 2 γ₂ := hf.comp_fst γ
  rw [integral_prod _ (integrable_pair hX hY), ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  have hi := (linear_mem N).integrable (by simp)
  have hj : Integrable (fun z => Real.sqrt (1 - t ^ 2) * ⟪f x, N z⟫) γ :=
    (hi.const_inner (f x)).const_mul _
  simp only [map_add, map_smul, inner_add_right, real_inner_smul_right]
  rw [integral_add (integrable_const _) hj, integral_const, integral_const_mul, integral_inner hi, linear_mean]
  simp

private theorem mixed_swap (hf : MemLp f 2 γ) (hh : MemLp h 2 γ)
    (ht : 0 < t) (ht1 : t < 1) :
    (∫ p : E × E, ⟪f p.1, h (t • p.1 + Real.sqrt (1 - t ^ 2) • p.2)⟫ ∂γ₂) =
      ∫ p : E × E, ⟪h p.1, f (t • p.1 + Real.sqrt (1 - t ^ 2) • p.2)⟫ ∂γ₂ := by
  have hp {a b : E → E} (ha : MemLp a 2 γ) (hb : MemLp b 2 γ) :
      AEStronglyMeasurable (fun p : E × E => ⟪a p.1, b p.2⟫) γ₂ :=
    (ha.comp_fst γ).aestronglyMeasurable.inner (hb.comp_snd γ).aestronglyMeasurable
  rw [integral_eq_ae ht ht1 (hp hf hh), integral_eq_ae ht ht1 (hp hh hf),
    ← integral_prod_swap]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  simp only [Prod.fst_swap, Prod.snd_swap]
  rw [K_symm, real_inner_comm]

private theorem mixed_sub (hf : MemLp f 2 γ) (hh : MemLp h 2 γ)
    (N : E →L[ℝ] E) (ht : 0 < t) (ht1 : t < 1) :
    (∫ p : E × E, ⟪f p.1, h (t • p.1 + Real.sqrt (1 - t ^ 2) • p.2)
        - N (t • p.1 + Real.sqrt (1 - t ^ 2) • p.2)⟫ ∂γ₂) =
      (∫ p : E × E, ⟪f p.1, h (t • p.1 + Real.sqrt (1 - t ^ 2) • p.2)⟫ ∂γ₂)
        - t * ∫ x, ⟪f x, N x⟫ ∂γ := by
  have hi {k : E → E} (hk : MemLp k 2 γ) :
      Integrable (fun p : E × E => ⟪f p.1, k (t • p.1 + Real.sqrt (1 - t ^ 2) • p.2)⟫) γ₂ :=
    integrable_pair (hf.comp_fst γ) (hk.comp_measurePreserving (Chaos.mix_stdGaussian ht ht1))
  simp_rw [inner_sub_right]
  rw [integral_sub (hi hh) (hi (linear_mem N)), mixed_linear hf N ht ht1]

/-- The expected inner product splits exactly into the trace from the
linear components and the correlation of the two residuals. -/
theorem score_decomposition (hf : ScoreData f M) (hh : ScoreData h N)
    (ht : 0 < t) (ht1 : t < 1) :
    (∫ p : E × E, ⟪f p.1 - M p.1, h (t • p.1 + Real.sqrt (1 - t ^ 2) • p.2)
        - N (t • p.1 + Real.sqrt (1 - t ^ 2) • p.2)⟫ ∂γ₂) =
      (∫ p : E × E, ⟪f p.1, h (t • p.1 + Real.sqrt (1 - t ^ 2) • p.2)⟫ ∂γ₂)
        - t * tr (M * N) := by
  have hz : (∫ x, ⟪h x - N x, M x⟫ ∂γ) = 0 := by
    have hm (u v : E) :
        (∫ x, ⟪u, h x - N x⟫ * ⟪x, v⟫ ∂γ) = ⟪u, (0 : E →L[ℝ] E) v⟫ := by
      simp only [hh.residual_orthogonal, zero_apply, inner_zero_right]
    rw [first_trace hh.residual_mem hf.symmetric hm, zero_mul, tr]
    exact map_zero (LinearMap.trace ℝ E)
  rw [mixed_swap hf.residual_mem hh.residual_mem ht ht1,
    mixed_sub hh.residual_mem hf.mem M ht ht1, hz, mul_zero, sub_zero,
    mixed_swap hh.residual_mem hf.mem ht ht1, mixed_sub hf.mem hh.mem N ht ht1,
    first_trace hf.mem hh.symmetric hf.first]

/-- The score correlation estimate, in unnormalized units. The error uses
the two separate residual energies. -/
theorem score_correlation (hf : ScoreData f M) (hh : ScoreData h N)
    (ht : 0 < t) (ht1 : t < 1) :
    t * tr (M * N) - t ^ 2 * Real.sqrt ((tr M - tr (M * M)) * (tr N - tr (N * N))) ≤
      ∫ p : E × E, ⟪f p.1, h (t • p.1 + Real.sqrt (1 - t ^ 2) • p.2)⟫ ∂γ₂ := by
  have hM : 0 ≤ tr M - tr (M * M) :=
    (integral_nonneg (fun _ => sq_nonneg _)).trans hf.residual_energy
  have hbound := vector_contraction hf.residual_mem hh.residual_mem hh.residual_centered
    hh.residual_orthogonal ht ht1
  rw [score_decomposition hf hh ht ht1] at hbound
  rw [Real.sqrt_mul hM, ← mul_assoc]
  have h := mul_le_mul
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hf.residual_energy) (sq_nonneg t))
    (Real.sqrt_le_sqrt hh.residual_energy) (Real.sqrt_nonneg _) (by positivity)
  linarith only [(abs_le.mp (hbound.trans h)).1]

end Scores

end Letters.Mehler
