import Six.OutputErrorCoarse
import Six.OutputAxesPilot
import Six.OutputSecondAxes

/-! # The finite-word score and estimator risk at the scheduled heat

The unnormalized entropy losses and the measured terminal charge
supply the score. The same score pays for the prediction on the
chosen high coordinates after their additional disclosure noise.
-/

noncomputable section
namespace Six.OutputError.Pilot

open Letters Letters.Channel MeasureTheory ProbabilityTheory Smoothed Real PilotCharge
  Comparison Finset OutputSecond FrameLabel FramePilotRef PhasePrice
open scoped ENNReal ProbabilityTheory RealInnerProductSpace Classical

variable {n : ℕ} (x : Word n) (k : Constants) {P Q : Space n →ₗ[ℝ] Space n}
    (a : Planes.Decomposition P Q) (w : ℝ) (r : Bool)
    {v : Reference} {i j : Row} {δ ξ u : ℝ}

local notation "F" => design a w r x v
local notation "S" => activeSet x a w r v
local notation "p" => P0 v.g v.s
local notation "q" => powerAt x a w r v (FramePilotRef.power a w r v)
local notation "K" => scoreRate (k.θ+u) ξ k.res
local notation "J" => TerminalRows.charge (x := x) (d := a) (w := w) (j := r) (v := v) (k := k) u

variable (s : Labels x k (design a w r x v))
    (h : PilotCharge.Record x k (design a w r x v) s v i j)

theorem frame_score (hv : Valid v δ) (hθ : 0 < k.θ) (hu : 0 < u) (ht : k.θ+u < 1)
    (hξ : 0 < ξ) (hξ' : ξ < 1) (hx : v.g*v.r ≤ ξ/8)
    (hJ : i.J = bU x k F s 1 - bU x k F s (1+ξ))
    (hD : i.D₁ = ∫ y, deviation x k F s 1 y ∂PilotCharge.law x k F)
    (hres : i.D₁ ≤ k.res * Comparison.residual v i j)
    (hR : i.R = J) :
    fullScore x k F s h S p (1+ξ/4) ≤ K * M v i j ∧
    pilotRisk x k F s h S ξ ≤ meanRate ξ k.res K * (1+d v.g) * M v i j := by
  have hp : 0 < v.s := by
    linarith only [hv.hδ,(abs_lt.mp hv.near.s_close).1,exp_one_gt_d9]
  have hp' : 0 ≤ p := (div_pos hp hv.hg).le
  have hq : ∀ l, 0 ≤ q l := fun _ => power_nonneg a w r v hv _
  have hs : ∀ l ∈ S, q l = p := by
    intro l hl
    simp only [powerAt,FramePilotRef.power,ite_eq_left (mem_filter.mp hl).2]
  have ht₀ := lt_add_of_pos_right k.θ hu
  have h₀ := physical x k F s h S p hθ ht₀ ht.le
  have h₁ := physical x k F s h S p hθ (ht₀.trans ht) le_rfl
  have he := clean_score x k F s h S q hq hs hp' hv.hg hθ ht₀ ht hξ hξ' (by linarith)
    hJ hD hres hR h₀ h₁
  exact ⟨he,risk_from_score x k F s h S hp' hv.hg hθ (ht₀.trans ht) hξ hξ' hx hJ hD hres
    (scoreRate_nonneg ht hξ k.res_nonneg) he⟩

end Six.OutputError.Pilot
