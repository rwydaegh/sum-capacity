import Six.OutputErrorFlow
import Six.OutputErrorSubdivide

/-! # The amplitude estimate from quadratic support

No differentiation under a conditional integral is required. The
support constant may depend on the dimension and on the smallest
noise variance. Subdivision removes that constant before the final
uniform estimate.
-/

noncomputable section
namespace Six.OutputError

open Real Comparison PhasePrice Frames Letters.Channel Set
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {v : Reference} {i j : Row} {f : Frame} {δ : ℝ}

theorem tangent_pair (hv : Valid v δ) {K b t : ℝ} (hK : 0 ≤ K) (ht : 0 ≤ t)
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

variable {n : ℕ} {P Q : Space n →ₗ[ℝ] Space n} (a : Planes.Decomposition P Q)
    (w : ℝ) (r : Bool)
local notation "V" => Block (active a w r) E
local notation "cs" => cosine a w r
local notation "q" => (1/C v.g v.s)
local notation "p" => (1/d v.g)
local notation "b" => bSq a w

theorem tangent_flow (hv : Valid v δ) {K D : ℝ} (hK : 0 ≤ K) {F : ℝ → ℝ}
    (S U H X Y R : V)
    (hR : ‖R‖^2 = i.eB/v.g) (hS : ‖S-q • U‖^2 ≤ K*M v j i)
    (hdiff : ‖Y-X‖ ≤ 3*(√f.B+√j.eB))
    (h₀ : ⟪linearScore cs q p (scale cs U + X) Y H,R⟫ = 0)
    (hflow : ∀ l ∈ Icc (0:ℝ) 1, ∃ W : Submodule ℝ V, ∃ _hW : W.HasOrthogonalProjection,
      linearScore cs q p (scale cs U + X + l • R) Y H ∈ W ∧
      ∀ u ∈ Icc (0:ℝ) 1, l ≤ u →
      F u - F l ≤ (u-l)*(2 * ⟪W.starProjection (fullScore cs p S U H),R⟫) + D*(u-l)^2) :
    v.a * (F 1 - F 0) ≤ amplitude v f i j (6*((√K+3)+2)) b (weight v b) := by
  let B := amplitude v f i j (6*((√K+3)+2)) b (weight v b)
  have ht := weight_nonneg a w hv
  have hop := squared_le a w r (coef_nonneg hv)
  have hs := le_sqrt_of_sq_le hS
  rw [sqrt_mul hK] at hs
  have h₁ := mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ (√b)⁻¹)
  have h₂ := mul_le_mul_of_nonneg_left hdiff ht
  have hh (l) (hl : l ∈ Icc (0:ℝ) 1) (u) (hu : u ∈ Icc (0:ℝ) 1) (hlu : l ≤ u) :
      v.a*F u - v.a*F l ≤ B*(u-l) + v.a*D*(u-l)^2 := by
    obtain ⟨W,hW,hm,hd⟩ := hflow l hl
    have hc := projected_bound cs (cosine_pos a w r) hl.1 ht (inverse_le a w r)
      hop S U H X Y R W hm
    have hp := linear_pair cs hl.1 ht hop _ _ _ _ h₀
    have hlt := mul_le_of_le_one_left ht hl.2
    have hpair := tangent_pair (i := i) (j := j) (f := f) («b» := b) hv
      (by positivity : 0 ≤ √K+3) ht hR
      (hc.trans (by
        unfold scoreFactor
        linarith only [h₁,h₂,mul_le_mul_of_nonneg_right hlt (norm_nonneg R),
          show 0 ≤ (√b)⁻¹ * √(M v j i) by positivity,
          show 0 ≤ √K * weight v b * (√f.B+√j.eB) by positivity]))
      (hp.trans (mul_le_mul_of_nonneg_right hlt (sq_nonneg _)))
    unfold B
    linarith only [mul_le_mul_of_nonneg_left (hd u hu hlu) (weight_bounds v hv).2.1,
      mul_le_mul_of_nonneg_right hpair (sub_nonneg.mpr hlu)]
  have he := support_upper (F := fun u => v.a*F u) zero_le_one hh
  simpa only [sub_zero,mul_one,mul_sub] using he

end Six.OutputError
