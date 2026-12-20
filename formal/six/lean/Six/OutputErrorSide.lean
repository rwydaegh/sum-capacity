import Six.OutputError
import Six.TerminalLow

/-! # The low replacement and the final change of frame

Both losses use the actual interference weight. The low loss uses
the joint pilot divergence drop of the terminal table.
-/

noncomputable section
namespace Six.OutputError

open Real Comparison PhasePrice Letters.Channel Frames TerminalRows

variable {k : Constants} {v : Reference} {f : Frame} {i j : Row} {δ : ℝ}

theorem gain_le (hv : Valid v δ) : v.g ≤ 1 := by linarith only [hv.hg']

theorem low_scale (hv : Valid v δ) (hβα : v.β ≤ v.α) :
    v.g * CL v.p ≤ 3 * √v.g := by
  have h₀ : (1:ℝ)/3 ≤ (exp 1)⁻¹ := by
    rw [← one_div]
    exact one_div_le_one_div_of_le (exp_pos _) exp_one_lt_three.le
  have hα : 1/4 ≤ v.α := by
    linarith only [h₀,hβα,hv.hδ,(abs_lt.mp hv.near.slope).1]
  exact (Payment.low_coefficients (lam := 0) (ε := 0) hv.hg (gain_le hv) hv.hp hα
    (by norm_num) (by linarith only [hα]) hv.hlow).1

theorem low_bound (hv : Valid v δ) (hβα : v.β ≤ v.α)
    (hsmall : 6*√v.g ≤ k.θ) {T τ : ℝ} (hτ : τ < 1)
    (hT : 0 ≤ T) (hTR : T ≤ CL v.p * (j.R / (1-τ))) :
    v.a * low k v T ≤ 27/(1-τ) * √(√v.g) * budget v f i j := by
  have hs := low_scale hv hβα
  have hq := (powers hv.hg (gain_le hv)).2.1
  have hp := sub_pos.mpr hτ
  have hg := sqrt_pos.mpr hv.hg
  have hd : 0 < k.θ - v.g * CL v.p := by linarith only [hsmall,hs,hg]
  have hcost : low k v T ≤ 3*T := by
    have hh : v.g * CL v.p * T / (k.θ - v.g * CL v.p) ≤ T := by
      rw [div_le_iff₀ hd,mul_comm T]
      exact mul_le_mul_of_nonneg_right (by linarith only [hsmall,hs]) hT
    unfold low
    linarith only [hh]
  obtain ⟨_,ha,ha',_⟩ := weight_bounds v hv
  have hj : j.R ≤ budget v f i j :=
    (M_bounds (j := i) hv.hg).2.1.trans (budget_bounds hv.hg).2.2.1
  calc
    _ ≤ 3*v.g * (3*(CL v.p * (j.R / (1-τ)))) :=
      mul_le_mul_of_nonneg_left hcost ha |>.trans
        (mul_le_mul ha' (mul_le_mul_of_nonneg_left hTR (by norm_num))
          (by positivity) (mul_nonneg (by norm_num) hv.hg.le))
    _ = 9*(v.g*CL v.p) * (j.R / (1-τ)) := by ring
    _ ≤ 9*(3*√(√v.g)) * (budget v f i j / (1-τ)) := by
      have := j.hR
      exact mul_le_mul (by linarith only [hs,hq])
        (div_le_div_of_nonneg_right hj hp.le) (by positivity) (by positivity)
    _ = _ := by ring

/-- At the measured receiver the low cost is evaluated at a conditional
unit-noise reading of the second word. -/
theorem low_physical {n : ℕ} (y : Word n) {P Q : Space n →ₗ[ℝ] Space n}
    (a : Planes.Decomposition P Q) (w : ℝ) (r : Bool)
    (hv : Valid v δ) (hβα : v.β ≤ v.α) (hsmall : 6*√v.g ≤ k.θ)
    {u : ℝ} (hτ : 0 < k.θ+u) (hτ' : k.θ+u < 1)
    (hR : j.R = charge (x := y) (d := a) (w := w) (j := r) (v := v) (k := k) u) :
    v.a * low k v (lowCost y a w r v) ≤
      27/(1-(k.θ+u)) * √(√v.g) * budget v f i j := by
  obtain ⟨_,hn,h⟩ := TerminalRows.physical y a w r v k u hv hτ hτ'
  exact low_bound hv hβα hsmall hτ' hn (by rw [hR]; exact h)

theorem precision_bounds (hv : Valid v δ) (hθ : k.θ ≤ 1/2) :
    1/v₀ k.θ (d v.g) - 1 ≤ 2*k.θ + √(√v.g) ∧
    1/v₀ k.θ (d v.g) ≤ 3 := by
  have he : 1/v₀ k.θ (d v.g) = 1/(1-k.θ)+1/d v.g := by simp [v₀]
  have ht : 1/(1-k.θ) ≤ 1+2*k.θ := by
    rw [div_le_iff₀ (by linarith only [hθ] : 0 < 1-k.θ)]
    linarith only [mul_le_mul_of_nonneg_left hθ k.θ_nonneg]
  have hd := (d_bounds hv.hg (gain_le hv)).2.1
  have hq := (powers hv.hg (gain_le hv)).2.2
  constructor <;> linarith only [hθ,ht,hd,he,hq]

theorem rotation_bound (hv : Valid v δ) (hθ : k.θ ≤ 1/2) :
    v.a * rotation k v f j ≤
      2*v.a*k.θ*f.B + 12 * √(√v.g) * budget v f i j := by
  obtain ⟨hp,hp'⟩ := precision_bounds hv hθ
  obtain ⟨_,ha,ha',_⟩ := weight_bounds v hv
  have hb : rotation k v f j ≤ (2*k.θ + √(√v.g))*f.B + 3*j.eB := by
    unfold rotation
    rw [div_eq_mul_one_div j.eB, mul_comm j.eB]
    exact add_le_add (mul_le_mul_of_nonneg_right hp f.hB)
      (mul_le_mul_of_nonneg_right hp' j.heB)
  obtain ⟨_,_,hj,hB⟩ := budget_bounds (f := f) (i := i) (j := j) hv.hg
  have h₁ := mul_le_mul_of_nonneg_left hB (sqrt_nonneg (√v.g))
  have h₂ := mul_le_mul_of_nonneg_left ((M_bounds hv.hg).1.trans hj) (sqrt_nonneg (√v.g))
  obtain ⟨h₃,h₄,_⟩ := powers hv.hg (gain_le hv)
  have hc := mul_le_mul_of_nonneg_right (h₃.trans h₄) j.heB
  have hB' := mul_le_mul_of_nonneg_right ha' (mul_nonneg (sqrt_nonneg (√v.g)) f.hB)
  have hE := mul_le_mul_of_nonneg_right ha' j.heB
  linarith only [h₁,h₂,hc,hB',hE,mul_le_mul_of_nonneg_left hb ha]

end Six.OutputError
