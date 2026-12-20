import Six.ResidualSplit

/-! Initial divergence with unequal noise levels. Normalize just the
private coordinates to the heat used by the shared coordinates. The
reference on each private coordinate equals its own noise variance. -/

noncomputable section
namespace Six.EntranceReal

open Letters Letters.Entropy Letters.ShiftLaw HeatBlocks FineRotation FineDiagonal
  Finset Real
open scoped RealInnerProductSpace

variable {ι κ E : Type} [Fintype ι] [Fintype κ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (e : OrthonormalBasis κ ℝ E) (p : Law ι) (V : ι → E)
    (Q : κ → ℝ) [DecidableEq κ] (A : Finset κ)
    {s t : ℝ}

def mask (i : ι) := diag e (fun j => if j ∈ A then 1 else 0) (V i)
private def change (s t : ℝ) (i : ι) :=
  diag e (fun j => if j ∈ A then 1 else √t / √s) (V i)

omit [Fintype ι] in
private theorem twice (s t : ℝ) :
    mask e (change e V A s t) A = mask e V A := by
  funext i
  apply e.repr.injective
  ext j
  simp only [OrthonormalBasis.repr_apply_apply, mask, change, diag_inner]
  split <;> simp

private theorem scale_energy (hs : 0 < s) (ht : 0 < t) (j : κ) :
    energy e p (center p (change e V A s t)) j =
      (if j ∈ A then 1 else t/s) * energy e p (center p V) j := by
  have he (i : ι) : center p (change e V A s t) i = change e (center p V) A s t i := by
    simp only [center, change, map_sub, map_sum, map_smul]
  simp only [energy, he, change, diag_inner, mul_pow]
  by_cases hj : j ∈ A
  · simp [hj]
  · simp only [hj, ↓reduceIte, div_pow, sq_sqrt ht.le, sq_sqrt hs.le, mul_sum]
    exact sum_congr rfl fun i _ => mul_left_comm _ _ _

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private theorem scale_divergence (hs : 0 < s) (ht : 0 < t) (hQ : ∀ j ∈ Aᶜ, Q j = 0) :
    D e p (center p V) Q (fun j => if j ∈ A then t else s) =
      D e p (center p (change e V A s t)) Q (fun _ => t) := by
  let S (j : κ) := if j ∈ A then t else s
  have he : centers e (center p V) S =
      centers e (center p (change e V A s t)) (fun _ => t) := by
    funext i
    apply e.repr.injective
    ext j
    have hc : center p (change e V A s t) i = change e (center p V) A s t i := by
      simp only [center, change, map_sub, map_sum, map_smul]
    simp only [OrthonormalBasis.repr_apply_apply, centers, hc, change, diag_inner, S]
    split
    · ring
    · have hp := sqrt_pos.mpr ht
      field_simp
  have hsum : (∑ j, (log (Q j + S j) + (energy e p (center p V) j + S j)/(Q j + S j) - 1)) -
        (∑ j, log (S j)) =
      (∑ j, (log (Q j+t) +
        (energy e p (center p (change e V A s t)) j+t)/(Q j+t) - 1)) - (∑ _ : κ, log t) := by
    rw [← sum_sub_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [scale_energy e p V A hs ht]
    by_cases hj : j ∈ A
    · simp [S,hj]
    · simp only [S, hj, ↓reduceIte, hQ j (mem_compl.mpr hj), zero_add]
      field_simp
      ring
  unfold D HeatBlocks.H
  rw [show (fun j => if j ∈ A then t else s) = S from rfl, he]
  linear_combination hsum

/-- This is the split at the original two labels, before the extra
readings of the interfering word. No assumption on dependence between
the two rows of the direct residual is required. -/
theorem initial_split (hs : 0 < s) (ht : 0 < t) (hQ : ∀ j ∈ Aᶜ, Q j = 0) :
    D e p (center p V) Q (fun j => if j ∈ A then t else s) ≤
      D e p (center p (mask e V A)) Q (fun _ => t) +
        (∑ j ∈ Aᶜ, energy e p (center p V) j) / s := by
  rw [scale_divergence e p V Q A hs ht hQ]
  have hw := ResidualSplit.warm e p (change e V A s t) Q A ht hQ
  change _ ≤ D e p (center p (mask e (change e V A s t) A)) Q (fun _ => t) + _ at hw
  rw [twice] at hw
  refine hw.trans_eq ?_
  congr 1
  rw [mul_sum, sum_div]
  refine sum_congr rfl fun j hj => ?_
  rw [scale_energy e p V A hs ht, ite_eq_right (mem_compl.mp hj)]
  field_simp

end Six.EntranceReal
