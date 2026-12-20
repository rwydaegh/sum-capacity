import Six.FineDecayBlocks

/-!
# The score paid for by a drop of the reference divergence

Increase the heat along a diagonal segment. The integrated change is
the weighted score at an interior point. Monotonicity then bounds the
score at the endpoint in any subset of the coordinates.
-/

noncomputable section
namespace Six.TerminalSegment

open MeasureTheory Letters Letters.Entropy Finset Real FineDiagonal HeatBlocks

variable {ι κ E : Type*} [Fintype ι] [Fintype κ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (e : OrthonormalBasis κ ℝ E) (p : Law ι) (V : ι → E)
    (Q S : κ → ℝ)

theorem score_mono (T : κ → ℝ) (hQ : ∀ k, 0 ≤ Q k)
    (hs : ∀ k, 0 < S k) (hst : ∀ k, S k ≤ T k) (k : κ) :
    J e p V Q T k ≤ J e p V Q S k := by
  have hp := add_pos_of_nonneg_of_pos (hQ k) (hs k)
  have he : (Q k + S k)^2 ≤ (Q k + T k)^2 :=
    pow_le_pow_left₀ hp.le (by linarith only [hst k]) 2
  exact le_of_mul_le_mul_left ((mul_le_mul_of_nonneg_right he
    (J_nonneg e p V Q T k)).trans (monotone e p V Q S T k (hQ k) hs hst))
    (sq_pos_of_pos hp)

theorem weighted (hQ : ∀ k, 0 ≤ Q k)
    (hs : ∀ k, 0 < S k) (ht : ∀ k, S k ≤ 1) :
    ∑ k, (1-S k) * J e p V Q (fun _ => 1) k ≤
      D e p V Q S - D e p V Q (fun _ => 1) := by
  let d := fun k => 1-S k
  have hd : ∀ k, 0 ≤ d k := fun k => sub_nonneg.mpr (ht k)
  obtain ⟨t, h, hh⟩ := segment_drop e p V Q S d hd hs
    (fun k => add_pos_of_nonneg_of_pos (hQ k) (hs k))
  have ht' : (fun k => S k + d k) = fun _ => 1 := by
    funext k
    exact add_sub_cancel _ _
  rw [ht'] at hh
  refine le_trans ?_ hh.le
  refine sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_ (hd k)
  apply score_mono e p V _ _ _ hQ
  · intro l
    exact add_pos_of_pos_of_nonneg (hs l) (mul_nonneg h.1.le (hd l))
  · intro l
    have hu := mul_le_of_le_one_left (hd l) h.2.le
    exact (add_le_add_right hu _).trans_eq (by unfold d; ring)

theorem subset (A : Finset κ) {τ : ℝ} (hτ : τ < 1)
    (hQ : ∀ k, 0 ≤ Q k) (hs : ∀ k, 0 < S k) (ht : ∀ k, S k ≤ 1)
    (ha : ∀ k ∈ A, S k ≤ τ) :
    ∑ k ∈ A, J e p V Q (fun _ => 1) k ≤
      (D e p V Q S - D e p V Q (fun _ => 1))/(1-τ) := by
  rw [le_div_iff₀ (sub_pos.mpr hτ),mul_comm,Finset.mul_sum]
  refine le_trans ?_ (weighted e p V Q S hQ hs ht)
  refine le_trans (sum_le_sum fun k hk =>
    mul_le_mul_of_nonneg_right (sub_le_sub_left (ha k hk) 1) (J_nonneg e p V Q _ k)) ?_
  exact sum_le_sum_of_subset_of_nonneg (subset_univ A)
    (fun k _ _ => mul_nonneg (sub_nonneg.mpr (ht k)) (J_nonneg e p V Q _ k))

end Six.TerminalSegment
