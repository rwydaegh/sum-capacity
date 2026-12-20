import Six.FineDecayBlocks
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Relative Fisher information with a continuous conditioning variable

We estimate each conditional score by the divergence at half the heat.
This provides a local integrable bound when the law of the pilot is
continuous, without a lower bound on posterior probabilities.
-/

noncomputable section
namespace Six.EntranceReal

open MeasureTheory Finset Filter HeatBlocks FineDiagonal Letters Letters.Entropy
open scoped Topology

variable {ι κ E Ω : Type} [Fintype ι] [Fintype κ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace Ω]
    (e : OrthonormalBasis κ ℝ E) (Q S : κ → ℝ)

theorem score_bound (p : Law ι) (V : ι → E) (hQ : ∀ i, 0 ≤ Q i)
    (hs : ∀ i, 0 < S i) (j : κ) :
    S j / 2 * J e p V Q S j ≤ D e p V Q (fun i => S i / 2) := by
  let L (i : κ) := S i / 2
  have hl (i : κ) : 0 < L i := half_pos (hs i)
  obtain ⟨t,ht,he⟩ := segment_drop e p V Q L L (fun i => (hl i).le) hl
    (fun i => add_pos_of_nonneg_of_pos (hQ i) (hl i))
  let T (i : κ) := L i + t * L i
  have ht₀ (i : κ) : 0 < T i :=
    add_pos (hl i) (mul_pos ht.1 (hl i))
  have ht₁ (i : κ) : T i ≤ S i := by
    have hu := mul_le_of_le_one_left (hl i).le ht.2.le
    unfold T
    unfold L at hu ⊢
    linarith only [hu]
  have hm := FineDiagonal.monotone e p V Q T S j (hQ j) ht₀ ht₁
  have hJ : J e p V Q S j ≤ J e p V Q T j := by
    have h₀ := add_pos_of_nonneg_of_pos (hQ j) (ht₀ j)
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos h₀)
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h₀.le
      (add_le_add_right (ht₁ j) (Q j)) 2) (J_nonneg e p V Q S j)).trans hm
  have hd := D_nonneg e p V Q (fun i => L i + L i) (fun i => add_pos (hl i) (hl i))
    (fun i => add_pos_of_nonneg_of_pos (hQ i) (add_pos (hl i) (hl i)))
  refine (mul_le_mul_of_nonneg_left hJ (hl j).le).trans ?_
  calc
    _ ≤ ∑ i, L i * J e p V Q T i :=
      single_le_sum (f := fun i => L i * J e p V Q T i)
        (fun i _ => mul_nonneg (hl i).le (J_nonneg _ _ _ _ _ _)) (mem_univ j)
    _ = _ := he
    _ ≤ _ := sub_le_self _ hd

variable (μ : Measure Ω) (p : Ω → Law ι) (V : Ω → ι → E)

/-- The input alphabet can be fixed independently of the conditioning
variable. Both the probabilities and the symbols may vary. -/
def Regular : Prop := ∀ T : κ → ℝ, Integrable (fun w => D e (p w) (V w) Q T) μ

variable (h : Regular e Q μ p V)

include h in
theorem score_measurable (hQ : ∀ i, 0 ≤ Q i) (hs : ∀ i, 0 < S i) (j : κ) :
    AEStronglyMeasurable (fun w => J e (p w) (V w) Q S j) μ := by
  classical
  let d (i : κ) : ℝ := if i = j then 1 else 0
  let T (t : ℝ) (i : κ) := S i + t * d i
  have h₀ : T 0 = S := by ext i; simp [T]
  let f (t : ℝ) (w : Ω) := -D e (p w) (V w) Q (T t)
  have hd (w : Ω) : HasDerivAt (fun t => f t w) (J e (p w) (V w) Q S j) 0 := by
    have hh (i : κ) : HasDerivAt (fun t => T t i) (d i) 0 := by
      simpa only [one_mul] using ((hasDerivAt_id' (0:ℝ)).mul_const (d i)).const_add (S i)
    refine (D_derivative e (p w) (V w) Q (T := T) hh (h₀.symm ▸ hs)
      (fun i => by rw [h₀]; exact add_pos_of_nonneg_of_pos (hQ i) (hs i))).neg.congr_deriv ?_
    simp [h₀, d]
  refine aestronglyMeasurable_of_tendsto_ae (𝓝[≠] (0:ℝ))
    (f := fun t w => t⁻¹ • (f (0+t) w - f 0 w)) ?_
    (ae_of_all _ fun w => (hd w).tendsto_slope_zero)
  intro t
  exact (((h (T (0+t))).neg.sub (h (T 0)).neg).const_mul t⁻¹).aestronglyMeasurable

include h in
theorem score_integrable (hQ : ∀ i, 0 ≤ Q i) (hs : ∀ i, 0 < S i) (j : κ) :
    Integrable (fun w => J e (p w) (V w) Q S j) μ := by
  refine ((h (fun i => S i / 2)).div_const (S j / 2)).mono'
    (score_measurable e Q S μ p V h hQ hs j) ?_
  refine ae_of_all _ fun w => ?_
  rw [Real.norm_of_nonneg (J_nonneg _ _ _ _ _ _)]
  exact (le_div_iff₀' (half_pos (hs j))).mpr (score_bound e Q S (p w) (V w) hQ hs j)

end Six.EntranceReal
