import Six.OutputErrorBlock
import Six.OutputErrorPath

/-! # The linear part of the projected score

All vectors in this calculation are Hilbert sums over the active axes.
Projection onto the space of observable functions costs no additional
dimension factor.
-/

noncomputable section
namespace Six.OutputError

open Real Comparison PhasePrice Frames Letters.Channel
open scoped RealInnerProductSpace

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The diagonal linear correction evaluated on the observed vector. -/
def linearScore (c : ι → ℝ) (q p : ℝ) (X Y H : Block ι E) :=
  scale (fun i => (q+p)/(c i)^2) (X - Y) - p • scale (fun i => (c i)⁻¹) H

/-- The score before forgetting the finer conditioning. -/
def fullScore (c : ι → ℝ) (p : ℝ) (S U H : Block ι E) :=
  scale (fun i => (c i)⁻¹) (S + p • (U-H))

theorem correction (c : ι → ℝ) (hc : ∀ i, 0 < c i)
    (q p l : ℝ) (S U H V Y R : Block ι E) :
    fullScore c p S U H - linearScore c q p (scale c U + V + l • R) Y H =
      scale (fun i => (c i)⁻¹) (S - q • U) +
      scale (fun i => (q+p)/(c i)^2) (Y - V) -
      l • scale (fun i => (q+p)/(c i)^2) R := by
  ext i
  have he : (q+p)/(c i)^2 * c i = (q+p)*(c i)⁻¹ := by
    have := hc i
    field_simp
  simp only [fullScore,linearScore,scale_apply,PiLp.sub_apply,PiLp.smul_apply,
    PiLp.add_apply,smul_sub,smul_add,smul_smul,he]
  module

theorem projected_bound (c : ι → ℝ) (hc : ∀ i, 0 < c i)
    {q p l t b : ℝ} (hl : 0 ≤ l) (ht : 0 ≤ t)
    (hrec : ∀ i, |(c i)⁻¹| ≤ (√b)⁻¹)
    (hop : ∀ i, |(q+p)/(c i)^2| ≤ t)
    (S U H V Y R : Block ι E)
    (W : Submodule ℝ (Block ι E)) [W.HasOrthogonalProjection]
    (hm : linearScore c q p (scale c U + V + l • R) Y H ∈ W) :
    ‖W.starProjection (fullScore c p S U H) -
      linearScore c q p (scale c U + V + l • R) Y H‖ ≤
      (√b)⁻¹*‖S-q • U‖ + t*‖Y-V‖ + l*t*‖R‖ := by
  have h := W.norm_starProjection_apply_le
    (fullScore c p S U H - linearScore c q p (scale c U + V + l • R) Y H)
  rw [map_sub, Submodule.starProjection_eq_self_iff.mpr hm,correction c hc] at h
  refine h.trans ((norm_sub_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add (scale_norm (by positivity) hrec _)
      (scale_norm ht hop _))) ?_))
  rw [norm_smul,Real.norm_of_nonneg hl,mul_assoc]
  exact mul_le_mul_of_nonneg_left (scale_norm ht hop R) hl

theorem linear_pair (c : ι → ℝ) {q p l t : ℝ} (hl : 0 ≤ l) (ht : 0 ≤ t)
    (hop : ∀ i, |(q+p)/(c i)^2| ≤ t)
    (X Y H R : Block ι E) (h₀ : ⟪linearScore c q p X Y H,R⟫ = 0) :
    ⟪linearScore c q p (X+l • R) Y H,R⟫ ≤ l*t*‖R‖^2 := by
  have he : linearScore c q p (X+l • R) Y H =
      linearScore c q p X Y H + l • scale (fun i => (q+p)/(c i)^2) R := by
    ext i
    simp only [linearScore,scale_apply,PiLp.sub_apply,PiLp.smul_apply,PiLp.add_apply]
    module
  rw [he,inner_add_left,h₀,zero_add,real_inner_smul_left,mul_assoc, sq,← mul_assoc t]
  apply mul_le_mul_of_nonneg_left _ hl
  exact ((le_abs_self _).trans (abs_real_inner_le_norm _ _)).trans
    (mul_le_mul_of_nonneg_right (scale_norm ht hop R) (norm_nonneg _))

end Six.OutputError
