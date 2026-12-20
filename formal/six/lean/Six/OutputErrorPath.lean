import Six.OutputErrorAmplitude

/-! # The amplitude estimate from score projection

Work in the real Hilbert space of square integrable random vectors.
Subtract the observable linear score before applying Cauchy-Schwarz.
The known pairing of that score with the displacement costs only a
quadratic term in the residual.
-/

noncomputable section
namespace Six.OutputError

open Real Comparison Set
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {v : Reference} {i j : Row} {f : Frame} {δ : ℝ} {K b t : ℝ}

def scoreFactor (v : Reference) (f : Frame) (i j : Row) (b t : ℝ) :=
  (√b)⁻¹ * √(M v j i) + t*(√f.B+√j.eB)

omit [InnerProductSpace ℝ E] in
theorem displacement (hv : Valid v δ) {R : E} (hR : ‖R‖^2 = i.eB/v.g) :
    v.g*‖R‖^2 = i.eB ∧ v.g*‖R‖ = √(v.g*i.eB) := by
  have he : v.g*‖R‖^2 = i.eB := by rw [hR,mul_div_cancel₀ _ hv.hg.ne']
  have hg := hv.hg
  refine ⟨he,?_⟩
  rw [← he, ← mul_assoc, ← sq, ← mul_pow, sqrt_sq (by positivity)]

private theorem pairing (hv : Valid v δ) (hK : 0 ≤ K) (ht : 0 ≤ t)
    {R S L : E} (hR : ‖R‖^2 = i.eB/v.g)
    (hS : ‖S-L‖ ≤ K*scoreFactor v f i j b t + t*‖R‖)
    (hL : ⟪L,R⟫ ≤ t*‖R‖^2) :
    v.a * (2 * ⟪S,R⟫) ≤ amplitude v f i j (6*(K+2)) b t := by
  obtain ⟨_,ha,ha',_⟩ := weight_bounds v hv
  obtain ⟨h₁,h₂⟩ := displacement hv hR
  have hc := ((le_abs_self _).trans (abs_real_inner_le_norm (S-L) R)).trans
    (mul_le_mul_of_nonneg_right hS (norm_nonneg _))
  rw [inner_sub_left] at hc
  let z := scoreFactor v f i j b t
  have hz : 0 ≤ z := by unfold z scoreFactor; positivity
  have hs : 2*⟪S,R⟫ ≤ 2*K*z*‖R‖ + 4*t*‖R‖^2 := by
    unfold z
    linarith only [hc,hL]
  have hg := hv.hg
  refine (mul_le_mul_of_nonneg_left hs ha).trans
    ((mul_le_mul_of_nonneg_right ha' (by positivity)).trans ?_)
  change _ ≤ 6*(K+2)*√(v.g*i.eB)*z + 6*(K+2)*t*i.eB
  rw [← h₂,← h₁]
  linarith only [show 0 ≤ v.g*‖R‖*z by positivity, show 0 ≤ K*t*v.g*‖R‖^2 by positivity]

theorem path (hv : Valid v δ) (hK : 0 ≤ K) (ht : 0 ≤ t)
    {H : ℝ → ℝ} {R : E} (hR : ‖R‖^2 = i.eB/v.g)
    (hflow : ∀ l ∈ Icc (0:ℝ) 1, ∃ S L : E, HasDerivAt H (2 * ⟪S,R⟫) l ∧
      ‖S-L‖ ≤ K*scoreFactor v f i j b t + l*t*‖R‖ ∧
      ⟪L,R⟫ ≤ l*t*‖R‖^2) :
    v.a * (H 1 - H 0) ≤ amplitude v f i j (6*(K+2)) b t := by
  let F (z) := v.a * H z
  have hd (l) (hl : l ∈ Icc (0:ℝ) 1) :
      DifferentiableAt ℝ F l ∧ deriv F l ≤ amplitude v f i j (6*(K+2)) b t := by
    obtain ⟨S,L,h,hS,hL⟩ := hflow l hl
    have hu := mul_le_of_le_one_left ht hl.2
    exact ⟨(h.const_mul v.a).differentiableAt, (h.const_mul v.a).deriv.trans_le
      (pairing hv hK ht hR (hS.trans (add_le_add le_rfl
        (mul_le_mul_of_nonneg_right hu (norm_nonneg R))))
        (hL.trans (mul_le_mul_of_nonneg_right hu (sq_nonneg _))))⟩
  have he := (convex_Icc (0:ℝ) 1).image_sub_le_mul_sub_of_deriv_le
    (fun l hl => (hd l hl).1.continuousAt.continuousWithinAt)
    (fun l hl => (hd l (interior_subset hl)).1.differentiableWithinAt)
    (fun l hl => (hd l (interior_subset hl)).2)
    0 (left_mem_Icc.mpr zero_le_one) 1 (right_mem_Icc.mpr zero_le_one) zero_le_one
  simpa only [F,sub_zero,mul_one,mul_sub] using he

end Six.OutputError
