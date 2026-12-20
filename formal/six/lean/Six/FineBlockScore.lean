import Six.FineBlock

/-! Restore the class means in the coordinate formula for the relative
Fisher information. This identifies the normalization used in the score
projection with the one in the diagonal heat derivative. -/

noncomputable section

namespace Six.FineBlock

open MeasureTheory ProbabilityTheory Letters Letters.Entropy Letters.Channel
  Letters.ShiftLaw Real Finset Six.Label FineRotation FineDiagonal FineInformation
open scoped RealInnerProductSpace

variable {n : ℕ} {κ α : Type} [Fintype κ] [Fintype α]
  (e : OrthonormalBasis κ ℝ (Space n)) (x : Word n) (s : Split x.p α) (Q : κ → ℝ)
  {t : ℝ}

local notation "γ" => stdGaussian (Space n)

def rel (t : ℝ) (a : α) (i : x.I) (w : Space n) :=
  let z := units (√t) x.X
  (√t)⁻¹ • score (s.post a) z (z i+w) - invA e Q t (√t • (z i+w) - x.μ s a)

theorem rel_lp (t : ℝ) (a : α) (i : x.I) : MemLp (rel e x s Q t a i) 2 γ := by
  let z := units (√t) x.X
  have hz : MemLp (fun w => z i+w) 2 γ := (memLp_const (z i)).add IsGaussian.memLp_two_id
  exact ((Heat.S_lp (s.post a) z i).const_smul (√t)⁻¹).sub
    (((hz.const_smul (√t)).sub (memLp_const (x.μ s a))).continuousLinearMap_comp (invA e Q t))

theorem rel_axis (ht : 0 < t) (a : α) (i : x.I) (w : Space n) (k : κ) :
    ⟪e k, rel e x s Q t a i w⟫ =
      relative e (x.fiber s a).p (x.fiber s a).X Q (fun _ => t) k i w := by
  let z := units (√t) x.X
  let v := (√t)⁻¹ • x.μ s a
  have hz : centers e (x.fiber s a).X (fun _ => t) = fun j : x.I => z j - v := by
    funext j
    rw [centers, diag_const]
    exact smul_sub _ _ _
  have hx : z i - v + w = z i + w - v := by abel
  have hy : (x.fiber s a).X i + √t • w = √t • (z i + w) - x.μ s a := by
    simp only [z, units, Word.fiber, smul_add, smul_inv_smul₀ (sqrt_pos.mpr ht).ne']
    abel
  unfold FineDiagonal.relative
  erw [hz, hx, score_translate (s.post a) z v (z i+w), diag_const, hy]
  simp only [rel, invA, inner_sub_right, real_inner_smul_right, diag_inner, z]

theorem condJ_eq (ht : 0 < t) :
    condJ e x s Q t = ∑ a, s.weight.prob a * ∑ i, (s.post a).prob i *
      ∫ w, ‖rel e x s Q t a i w‖^2 ∂γ := by
  unfold condJ J
  refine sum_congr rfl fun a _ => congrArg (s.weight.prob a * ·) ?_
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  have hi (k : κ) : MemLp (fun w => ⟪e k, rel e x s Q t a i w⟫) 2 γ :=
    (rel_lp e x s Q t a i).continuousLinearMap_comp (innerSL ℝ (e k))
  simp_rw [← rel_axis e x s Q ht a i, ← e.sum_sq_inner_right,
    integral_finsetSum _ (fun k _ => (hi k).integrable_sq), ← mul_sum]
  rfl

end Six.FineBlock
