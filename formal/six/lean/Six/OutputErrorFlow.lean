import Six.OutputErrorProject

/-! # Amplitude comparison in Hilbert coordinates

The second word contributes its clean observation and the independently
heated mean. Their difference is the sum of two noises and a residual.
Only the rotated noises are measured, so their cost is proportional
to the sum of squared sines.
-/

noncomputable section
namespace Six.OutputError

open Real Comparison PhasePrice Frames Letters.Channel Set
open scoped RealInnerProductSpace

variable {n : ℕ} {P Q : Space n →ₗ[ℝ] Space n} (a : Planes.Decomposition P Q)
    (w : ℝ) (r : Bool)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {v : Reference} {i j : Row} {f : Frame} {δ : ℝ}

local notation "I" => active a w r
local notation "V" => Block I E
local notation "sn" => sine a w r
local notation "cs" => cosine a w r

theorem readings (B μ N Z : V) {t : ℝ} (ht : t ≤ 2)
    (hN : ∀ l, ‖N l‖^2 = t) (hZ : ∀ l, ‖Z l‖^2 = 1)
    (hB : f.B = Frames.B a w) (hR : ‖B-μ‖^2 ≤ j.eB) :
    ‖scale sn (μ+N) - scale sn (B+Z)‖ ≤ 3*(√f.B+√j.eB) := by
  have hn : ‖scale sn N‖ ≤ 2*√f.B := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [noise_energy a w r hN, mul_pow, sq_sqrt f.hB, hB]
    exact mul_le_mul_of_nonneg_right (by linarith only [ht]) (B_nonneg a w)
  have hz : ‖scale sn Z‖ ≤ √f.B := by
    apply le_sqrt_of_sq_le
    rw [noise_energy a w r hZ,one_mul,hB]
  have hr : ‖scale sn (B-μ)‖ ≤ √j.eB := by
    have h := scale_norm zero_le_one (fun l => (axis_bounds a w r l).1) (B-μ)
    rw [one_mul] at h
    exact h.trans (le_sqrt_of_sq_le hR)
  have he : scale sn (μ+N) - scale sn (B+Z) =
      (scale sn N - scale sn Z) - scale sn (B-μ) := by
    ext l
    simp only [scale_apply,PiLp.sub_apply,PiLp.add_apply,smul_add,smul_sub]
    abel
  rw [he]
  refine (norm_sub_le _ _).trans ((add_le_add (norm_sub_le _ _) hr).trans ?_)
  linarith only [hn,hz,sqrt_nonneg j.eB]

def weight (v : Reference) (b : ℝ) := (1/C v.g v.s + 1/d v.g)/b

theorem coef_nonneg (hv : Valid v δ) : 0 ≤ 1/C v.g v.s + 1/d v.g := by
  have hc : 0 < C v.g v.s := by unfold C; linarith only [first_power hv]
  have hd := d_pos hv.hg
  positivity

theorem weight_nonneg (hv : Valid v δ) :
    0 ≤ weight v (bSq a w) := div_nonneg (coef_nonneg hv) (bSq_pos a w).le

local notation "q" => (1/C v.g v.s)
local notation "p" => (1/d v.g)
local notation "b" => bSq a w

/-- Only the flow identity with the finer score, observability of the
linear correction and the initial orthogonality are required along the
path. The same pilot Fisher bound works for every amplitude. -/
theorem flow (hv : Valid v δ) {K : ℝ} (hK : 0 ≤ K) {F : ℝ → ℝ}
    (S U H X Y R : V)
    (hR : ‖R‖^2 = i.eB/v.g) (hS : ‖S-q • U‖^2 ≤ K*M v j i)
    (hdiff : ‖Y-X‖ ≤ 3*(√f.B+√j.eB))
    (h₀ : ⟪linearScore cs q p (scale cs U + X) Y H,R⟫ = 0)
    (hflow : ∀ l ∈ Icc (0:ℝ) 1, ∃ W : Submodule ℝ V, ∃ _hW : W.HasOrthogonalProjection,
      linearScore cs q p (scale cs U + X + l • R) Y H ∈ W ∧
      HasDerivAt F (2 * ⟪W.starProjection (fullScore cs p S U H),R⟫) l) :
    v.a * (F 1 - F 0) ≤ amplitude v f i j (6*((√K+3)+2)) b (weight v b) := by
  have ht := weight_nonneg a w hv
  have hop := squared_le a w r (coef_nonneg hv)
  apply path hv (by positivity : 0 ≤ √K+3) ht hR
  intro l hl
  obtain ⟨W,hW,hm,hd⟩ := hflow l hl
  refine ⟨_,_,hd,?_,linear_pair cs hl.1 ht hop _ _ _ _ h₀⟩
  have hh := projected_bound cs (cosine_pos a w r) hl.1 ht (inverse_le a w r)
    hop S U H X Y R W hm
  refine hh.trans (add_le_add ?_ le_rfl)
  have hs := le_sqrt_of_sq_le hS
  rw [sqrt_mul hK] at hs
  have h₁ := mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ (√b)⁻¹)
  have h₂ := mul_le_mul_of_nonneg_left hdiff ht
  unfold scoreFactor
  linarith only [h₁,h₂,show 0 ≤ (√b)⁻¹ * √(M v j i) by positivity,
    show 0 ≤ √K * weight v b * (√f.B+√j.eB) by positivity]

end Six.OutputError
