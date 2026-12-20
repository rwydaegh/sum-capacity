import Six.OutputErrorAverage
import Six.OutputError

/-! # The short interval for the mean given the unit pilot

Both comparisons use the selected table and the posterior of its tag
given the degraded pilot. In the reverse direction we compare at w'
with the diagonal reference w' + Q. This reference is noisier than
the mean reading, so the extra variance does not cost information.
-/

noncomputable section
namespace Six.OutputError

open MeasureTheory ProbabilityTheory InformationTheory Letters Letters.Channel
  FineBlock FineInformation Real PilotCharge Comparison
open scoped ENNReal ProbabilityTheory

variable {n : ℕ} (x : Word n) (k : Constants) (F : Design x) (s : Labels x k F)
    {v : Reference} {i j : Row} (h : PilotCharge.Record x k F s v i j)

local notation "U" => 1-k.θ
local notation "K" => terminalPrior x k F s h (U)
local notation "ν" => terminalLaw x k F s h (U)
local notation "μ" => tagMean x k F s
local notation "D" => averagedLoss x k F s h (U)

def pilotInfo (w : ℝ) := meanInfo F.basis K ν μ w

private theorem mean_bound (a : Tag x F) : ‖μ a‖^2 ≤ ‖F.symbol‖^2 := by
  apply pow_le_pow_left₀ (norm_nonneg _)
  let p := (s a.1).post a.2
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ j, p.prob j * ‖F.symbol‖ := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [norm_smul,Real.norm_of_nonneg (p.nonneg j)]
      exact mul_le_mul_of_nonneg_left (norm_le_pi_norm F.symbol j) (p.nonneg j)
    _ = _ := by rw [← Finset.sum_mul,p.total,one_mul]

theorem interval {ξ : ℝ} (hθ : 0 < k.θ) (hξ : 0 < ξ) (hξ' : ξ < 1)
    (hx : v.g*v.r ≤ ξ/8)
    (hJ : i.J = bU x k F s 1 - bU x k F s (1+ξ))
    (hD : i.D₁ = ∫ y, deviation x k F s 1 y ∂law x k F) :
    pilotInfo x k F s h (1+ξ/4) - pilotInfo x k F s h (1+3*ξ/4) ≤
      i.J + 24/ξ * i.D₁ := by
  let w := 1+3*ξ/4
  have hw : 1 ≤ w := by unfold w; linarith only [hξ]
  have hw' := one_pos.trans_le hw
  have h₀ (l) := variance_nonneg x k F s h l
  have h₁ (l) := (variance_upper x k F s h l).trans hx
  have h₂ : (D) 1 = ENNReal.ofReal i.D₁ := by
    rw [hD, averagedLoss_eq x k F s h _ one_pos]
  have hi : 0 ≤ i.D₁ := by
    rw [hD]
    exact integral_nonneg (fun y => condD_nonneg F.basis (PilotCharge.conditional x k F y)
      (s y) F.Q one_pos h₀)
  have he : (D 1).toReal = i.D₁ := by rw [h₂,ENNReal.toReal_ofReal hi]
  have hf : (D) 1 ≠ ∞ := by rw [h₂]; exact ENNReal.ofReal_ne_top
  have hmono := averagedLoss_anti x k F s h (U) zero_le_one hw
  have hf' := ne_top_of_le_ne_top hf hmono
  have hcost := (ENNReal.toReal_mono hf hmono).trans_eq he
  have ha := forward_average F.basis F.symbol K ν (fun l => F.Q l+1)
    (tagMean_meas x k F s h) one_pos (fun l => by linarith only [h₀ l])
    (fun l => by linarith only [h₁ l,hξ'] : ∀ l, F.Q l + 1 ≤ 2) (by norm_num)
    hf (by positivity : 0 < ξ/8) (w := 1+ξ/4) (fun l => by linarith only [h₁ l])
  have hb := backward_average F.basis F.symbol K ν (fun l => F.Q l+w)
    (tagMean_meas x k F s h) hw' (mean_bound x k F s)
    (fun l => le_add_of_nonneg_left (h₀ l))
    (fun l => by unfold w; linarith only [h₁ l,hξ'] : ∀ l, F.Q l + w ≤ 2) (by norm_num)
    hf' (by positivity : 0 < ξ/4)
  change pilotInfo x k F s h (1+ξ/4) ≤ trialInfo x k F s h (U) 1 + 2*(D 1).toReal/(ξ/8) at ha
  change trialInfo x k F s h (U) (w+ξ/4) ≤ pilotInfo x k F s h w + 2*(D w).toReal/(ξ/4) at hb
  rw [trialInfo_one x k F s h hθ one_pos, he] at ha
  rw [show w+ξ/4 = 1+ξ by unfold w; ring, trialInfo_one x k F s h hθ (by positivity)] at hb
  have hc := hb.trans (add_le_add le_rfl (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hcost zero_le_two) (by positivity)))
  rw [hJ]
  change pilotInfo x k F s h (1+ξ/4) - pilotInfo x k F s h w ≤ _
  linear_combination ha + hc

end Six.OutputError
