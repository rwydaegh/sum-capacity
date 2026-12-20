import Six.EntranceRealScore
import Six.EntranceRealHeat

/-! Conditional heat flow along a diagonal variance curve. The rate
and projection inequalities use the same averaged scores. -/

noncomputable section
namespace Six.EntranceReal

open MeasureTheory Filter HeatBlocks FineDiagonal Letters.Entropy
open scoped Topology

variable {ι κ E Ω : Type} [Fintype ι] [Fintype κ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace Ω]
    (e : OrthonormalBasis κ ℝ E) (Q : κ → ℝ)
    (μ : Measure Ω) (p : Ω → Law ι) (V : Ω → ι → E)

def cost (S : κ → ℝ) := ∫ w, D e (p w) (V w) Q S ∂μ
def fisher (S : κ → ℝ) (i : κ) := ∫ w, J e (p w) (V w) Q S i ∂μ

theorem cost_nonneg (S : κ → ℝ) (hQ : ∀ i, 0 ≤ Q i) (hs : ∀ i, 0 < S i) :
    0 ≤ cost e Q μ p V S :=
  integral_nonneg fun _ => D_nonneg _ _ _ _ _ hs
    (fun i => add_pos_of_nonneg_of_pos (hQ i) (hs i))

omit [BorelSpace E] in
theorem fisher_nonneg (S : κ → ℝ) (i : κ) : 0 ≤ fisher e Q μ p V S i :=
  integral_nonneg fun _ => J_nonneg _ _ _ _ _ _

variable (h : Regular e Q μ p V) (hQ : ∀ i, 0 ≤ Q i)

include h hQ in
theorem projection (S T : κ → ℝ) (hs : ∀ i, 0 < S i) (hst : ∀ i, S i ≤ T i)
    (j : κ) : (Q j + T j)^2 * fisher e Q μ p V T j ≤
      (Q j + S j)^2 * fisher e Q μ p V S j := by
  unfold fisher
  rw [← integral_const_mul, ← integral_const_mul]
  exact integral_mono
    ((score_integrable e Q T μ p V h hQ (fun i => (hs i).trans_le (hst i)) j).const_mul _)
    ((score_integrable e Q S μ p V h hQ hs j).const_mul _)
    (fun _ => FineDiagonal.monotone _ _ _ _ _ _ _ (hQ j) hs hst)

include h hQ in
theorem cost_derivative (T d : ℝ → κ → ℝ) (u : ℝ)
    (hd : ∀ t i, HasDerivAt (fun v => T v i) (d t i) t)
    (hc : ∀ i, ContinuousAt (fun t => d t i) u) (hs : ∀ i, 0 < T u i) :
    HasDerivAt (fun t => cost e Q μ p V (T t))
      (-(∑ i, d u i * fisher e Q μ p V (T u) i)) u := by
  let L (i : κ) := T u i / 2
  have hl (i : κ) : 0 < L i := half_pos (hs i)
  let A (i : κ) := ‖d u i‖ + 1
  let U := {t : ℝ | ∀ i, L i < T t i ∧ ‖d t i‖ < A i}
  have hu : U ∈ 𝓝 u := by
    refine eventually_all.mpr fun i => ?_
    exact ((hd u i).continuousAt.eventually (lt_mem_nhds (half_lt_self (hs i)))).and
      ((hc i).norm.eventually (gt_mem_nhds (lt_add_one _)))
  let F (t : ℝ) (w : Ω) := D e (p w) (V w) Q (T t)
  let F' (t : ℝ) (w : Ω) := -(∑ i, d t i * J e (p w) (V w) Q (T t) i)
  let B (w : Ω) := ∑ i, A i * J e (p w) (V w) Q L i
  have hi (i : κ) (_ : i ∈ Finset.univ) :=
    (score_integrable e Q (T u) μ p V h hQ hs i).const_mul (d u i)
  have hi' : Integrable (F' u) μ := (integrable_finsetSum _ hi).neg
  have hb : Integrable B μ := integrable_finsetSum _ fun i _ =>
    (score_integrable e Q L μ p V h hQ hl i).const_mul (A i)
  have bound (w : Ω) (t : ℝ) (ht : t ∈ U) : ‖F' t w‖ ≤ B w := by
    unfold F'
    rw [norm_neg]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    have hl' (j : κ) : L j ≤ T t j := (ht j).1.le
    have hm := FineDiagonal.monotone e (p w) (V w) Q L (T t) i (hQ i) hl hl'
    have hJ := J_nonneg e (p w) (V w) Q (T t) i
    rw [norm_mul, Real.norm_of_nonneg hJ]
    refine mul_le_mul (ht i).2.le ?_ hJ ((norm_nonneg _).trans (ht i).2.le)
    have h₀ := add_pos_of_nonneg_of_pos (hQ i) (hl i)
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos h₀)
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h₀.le
      (add_le_add_right (hl' i) (Q i)) 2) hJ).trans hm
  have hdiff (w : Ω) (t : ℝ) (ht : t ∈ U) : HasDerivAt (fun r => F r w) (F' t w) t := by
    have hp (i : κ) := (hl i).trans (ht i).1
    exact D_derivative e (p w) (V w) Q (T := T) (hd t) hp
      (fun i => add_pos_of_nonneg_of_pos (hQ i) (hp i))
  have he := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F') hu
    (Eventually.of_forall fun t => (h (T t)).aestronglyMeasurable)
    (h (T u)) hi'.aestronglyMeasurable (ae_of_all _ bound) hb (ae_of_all _ hdiff)
  refine he.2.congr_deriv ?_
  unfold F' fisher
  rw [integral_neg, integral_finsetSum _ hi]
  simp_rw [integral_const_mul]

end Six.EntranceReal
