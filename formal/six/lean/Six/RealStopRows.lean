import Six.EntranceRealHeat
import Six.HeatBlocksLaw

/-! At the last amplitude both rows have the same residual variance
in the new units. The interfering word has coefficient √(eℓ) in its
own reference units. -/

noncomputable section
namespace Six.EntranceReal.Stop

open Comparison Comparison.TwoRows Real HeatBlocks FineRotation Finset
open scoped RealInnerProductSpace

variable {κ E : Type} [Fintype κ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (e : OrthonormalBasis κ ℝ E) (row : κ → Bool)
    (k : Constants) (v : Reference) (f : Frame) (j : Row) (b : Heats)
    {δ : ℝ} (hv : Valid v δ)

def factor (l : Bool) := exp 1 / (base v l * amplitude k v b l)

include hv in
theorem factor_pos (l : Bool) : 0 < factor k v b l :=
  div_pos (exp_pos _) (mul_pos (amplitudes k v b hv l).1 (amplitudes k v b hv l).2.1)

theorem noise_pos : 0 < 2 * b.d := mul_pos two_pos (mul_pos (exp_pos _) b.η_pos)

include hv in
theorem noise_eq (l : Bool) :
    factor k v b l * target k v b b.ell l = 2 * b.d := by
  obtain ⟨hb,ha,hm⟩ := amplitudes k v b hv l
  have he : target k v b b.ell l = base v l * amplitude k v b l * (1 - b.ell) := by
    change base v l * amplitude k v b l -
      (base v l - TwoRows.noise k v l) * amplitude k v b l ^ 2 = _
    rw [show base v l - TwoRows.noise k v l = interference k v l by
      rw [(references k v hv l).2.2.2, add_sub_cancel_right]]
    linear_combination -(amplitude k v b l) * hm
  rw [factor,he,← mul_assoc,div_mul_cancel₀ _ (mul_pos hb ha).ne',Heats.d,Heats.ell]
  ring

include hv in
theorem target_pos (l : Bool) : 0 < target k v b b.ell l :=
  pos_of_mul_pos_right ((noise_eq k v b hv l).trans_gt (noise_pos b)) (factor_pos k v b hv l).le

include hv in
theorem signal_eq (l : Bool) :
    √(factor k v b l) * amplitude k v b l =
      √(exp 1 * b.ell) * (√(interference k v l))⁻¹ := by
  obtain ⟨hb,ha,hm⟩ := amplitudes k v b hv l
  have hi : 0 < interference k v l := one_pos.trans_le (references k v hv l).1
  apply (sq_eq_sq₀ (mul_nonneg (sqrt_nonneg _) ha.le)
    (mul_nonneg (sqrt_nonneg _) (inv_nonneg.mpr (sqrt_nonneg _)))).mp
  rw [mul_pow,mul_pow,inv_pow,sq_sqrt (factor_pos k v b hv l).le,
    sq_sqrt (mul_pos (exp_pos _) b.ell_pos).le,sq_sqrt hi.le,factor]
  field_simp
  exact hm.trans (mul_comm _ _)

include hv in
theorem noise_map (z : E) :
    rootMap e (factor k v b ∘ row) (rootMap e (target k v b b.ell ∘ row) z) =
      √(2 * b.d) • z := by
  apply e.repr.injective
  ext i
  simp only [OrthonormalBasis.repr_apply_apply, rootMap, diag_inner, Function.comp_apply,
    real_inner_smul_right, ← mul_assoc, ← sqrt_mul (factor_pos k v b hv _).le, noise_eq k v b hv]

include hv in
theorem signal_map (x : E) :
    rootMap e (factor k v b ∘ row) (FineRotation.diag e (amplitude k v b ∘ row) x) =
      √(exp 1*b.ell) • inverseRoot e (interference k v ∘ row) x := by
  apply e.repr.injective
  ext i
  simp only [OrthonormalBasis.repr_apply_apply, rootMap, inverseRoot, diag_inner,
    Function.comp_apply, real_inner_smul_right, ← mul_assoc, signal_eq k v b hv]

include hv in
theorem reading_map (m x z : E) :
    rootMap e (factor k v b ∘ row)
      (m + FineRotation.diag e (amplitude k v b ∘ row) x +
        rootMap e (target k v b b.ell ∘ row) z) =
      rootMap e (factor k v b ∘ row) m +
        √(exp 1*b.ell) • inverseRoot e (interference k v ∘ row) x +
        √(2 * b.d) • z := by
  rw [map_add, map_add, signal_map e row k v b hv, noise_map e row k v b hv]

def Counts : Prop :=
  ∀ l, ((univ.filter (fun i => row i = l)).card : ℝ) = length f j l

theorem shift (hc : Counts row f j) :
    (∑ i, log (factor k v b (row i))) =
      entropyShift k v f j b false + entropyShift k v f j b true := by
  have he (l : Bool) : (∑ i ∈ univ.filter (fun i => row i = l), log (factor k v b (row i))) =
      entropyShift k v f j b l := by
    calc
      _ = ∑ _i ∈ univ.filter (fun i => row i = l), log (factor k v b l) :=
        sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]
      _ = _ := by rw [sum_const, nsmul_eq_mul, hc l]; rfl
  rw [← sum_fiberwise univ row, Fintype.sum_bool, he, he, add_comm]

include hv in
theorem standardized_shift (hc : Counts row f j) :
    (∑ _i : κ, log (2 * b.d)) =
      (∑ i, log (target k v b b.ell (row i))) +
        (entropyShift k v f j b false + entropyShift k v f j b true) := by
  rw [← shift row k v f j b hc, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← noise_eq k v b hv (row i), log_mul (factor_pos k v b hv _).ne'
    (target_pos k v b hv _).ne', add_comm]

end Six.EntranceReal.Stop
