import Six.OutputErrorInterval
import Six.OutputErrorRows

/-! # Prediction from the disclosed pilot and the class mean

The entropy comparison controls the short interval for the mean given
the unit pilot. Replacing the high coordinates of that pilot by their
noisier reading costs the integrated conditional relative score.
-/

noncomputable section
namespace Six.OutputError

open Real Comparison PilotCharge Letters.Channel MeasureTheory

def gap (ξ : ℝ) := 1/(1+ξ/4) - 1/(1+3*ξ/4)

theorem gap_pos {ξ : ℝ} (hξ : 0 < ξ) : 0 < gap ξ :=
  sub_pos.mpr (one_div_lt_one_div_of_lt (by positivity) (by linarith only [hξ]))

def meanRate (ξ ρ K : ℝ) := (1 + 24/ξ*ρ + K) / gap ξ

def pilotRate (ξ ρ K : ℝ) := 4 * (1 + meanRate ξ ρ K)

theorem rates_nonneg {ξ ρ K : ℝ} (hξ : 0 < ξ) (hρ : 0 ≤ ρ) (hK : 0 ≤ K) :
    0 ≤ meanRate ξ ρ K ∧ 0 ≤ pilotRate ξ ρ K := by
  have hh := gap_pos hξ
  unfold pilotRate meanRate
  constructor <;> positivity

section Mean

variable {n : ℕ} (x : Word n) (k : Constants) (F : Design x) (s : Labels x k F)
    {v : Reference} {i j : Row} (h : PilotCharge.Record x k F s v i j)

/-- The only information in the upper bound is the loss on changing
the side reading. The interval for the original side reading has
already been integrated over the actual tag kernel. -/
theorem mean_error {ξ K score risk change : ℝ}
    (hg : 0 < v.g) (hθ : 0 < k.θ) (hξ : 0 < ξ) (hξ' : ξ < 1)
    (hx : v.g*v.r ≤ ξ/8)
    (hJ : i.J = bU x k F s 1 - bU x k F s (1+ξ))
    (hD : i.D₁ = ∫ y, deviation x k F s 1 y ∂law x k F)
    (hres : i.D₁ ≤ k.res * Comparison.residual v i j)
    (hK : 0 ≤ K) (hscore : score ≤ K * M v i j)
    (hchange : change ≤ pilotInfo x k F s h (1+ξ/4) -
      pilotInfo x k F s h (1+3*ξ/4) + d v.g * score)
    (hmmse : gap ξ * risk ≤ change) :
    risk ≤ meanRate ξ k.res K * (1+d v.g) * M v i j := by
  have hh := interval x k F s h hθ hξ hξ' hx hJ hD
  have hn := M_nonneg (i := i) (j := j) hg
  have hQ := residual_nonneg v i j hg
  have h₁ : i.J ≤ M v i j := by unfold M; linarith only [hQ,i.hR]
  have h₂ : Comparison.residual v i j ≤ M v i j := by unfold M; linarith only [i.hJ,i.hR]
  have h₃ := hres.trans (mul_le_mul_of_nonneg_left h₂ k.res_nonneg)
  have hc := mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ 24/ξ)
  have hd := d_pos hg
  have hρ := k.res_nonneg
  apply le_of_mul_le_mul_left _ (gap_pos hξ)
  rw [meanRate,← mul_assoc,← mul_assoc,mul_div_cancel₀ _ (gap_pos hξ).ne']
  linarith only [hmmse,hchange,hh,h₁,hc,mul_le_mul_of_nonneg_left hscore hd.le,
    show 0 ≤ (1+24/ξ*k.res)*d v.g*M v i j by positivity, mul_nonneg hK hn]

end Mean

section Prediction

variable {E : Type*} [NormedAddCommGroup E] {v : Reference} {i j : Row} {f : Frame}

private theorem sq_pair (X Y : E) : ‖X+Y‖^2 ≤ 2*(‖X‖^2+‖Y‖^2) := by
  nlinarith only [pow_le_pow_left₀ (norm_nonneg _) (norm_add_le X Y) 2,
    sq_nonneg (‖X‖-‖Y‖)]

/-- The trial estimate uses the observed high coordinates and the
conditional prediction of the label mean. Its three errors are the
high noise, the contracted residual, and the contracted mean error. -/
theorem prediction {ξ ρ K risk : ℝ} (hg : 0 < v.g) (hξ : 0 < ξ)
    (hρ : 0 ≤ ρ) (hK : 0 ≤ K) {X Y Z : E}
    (hX : ‖X‖^2 ≤ (1+d v.g)*f.B)
    (hY : ‖Y‖^2 ≤ i.eB)
    (hZ : ‖Z‖^2 ≤ meanRate ξ ρ K * (1+d v.g) * M v i j)
    (htrial : risk ≤ ‖X+(Y+Z)‖^2) :
    risk ≤ pilotRate ξ ρ K * (1+d v.g) * (M v i j + f.B) := by
  have he := (M_bounds (i := i) (j := j) hg).1
  have hn := M_nonneg (i := i) (j := j) hg
  have hd := d_pos hg
  have hB := f.hB
  have hr := (rates_nonneg hξ hρ hK).1
  unfold pilotRate
  linarith only [htrial,sq_pair X (Y+Z),sq_pair Y Z,hX,hY,hZ,he,
    show 0 ≤ d v.g * M v i j by positivity,
    show 0 ≤ (1+d v.g)*f.B by positivity,
    show 0 ≤ meanRate ξ ρ K * (1+d v.g)*f.B by positivity]

end Prediction

end Six.OutputError
