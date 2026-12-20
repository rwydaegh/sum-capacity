import Six.OutputErrorAccount
import Six.OutputErrorJoint
import Six.OutputErrorGiven
import Six.OutputErrorPilotDrop

/-! # The clean high score with the private reading disclosed

The reference already includes the early pilot variance. The cost
is the terminal pilot charge plus the information of the extra mean
reading in the original posterior experiment.
-/

noncomputable section
namespace Six.OutputError.Pilot

open Letters Letters.Channel MeasureTheory ProbabilityTheory Smoothed Real PilotCharge
  Comparison Six.OutputError.Gaussian
open scoped ENNReal ProbabilityTheory RealInnerProductSpace

variable {n : ℕ} (x : Word n) (k : Constants) (F : Design x) (s : Labels x k F)
    {v : Reference} {i j : Row} (h : PilotCharge.Record x k F s v i j)
    (S : Finset (Fin F.dimK))

local notation "V" => Space (Fintype.card S)
local notation "A" => Space F.dimV
local notation "b" => EuclideanSpace.basisFun (Fin (Fintype.card S)) ℝ
local notation "γ" => stdGaussian A
local notation "μ" => cleanLaw x k F s h S
local notation "L" => cleanSide x k F S
local notation "X" => cleanHigh x k F S
local notation "J" => selected x F S
local notation "M₀" => scaledMean x k F s S
local notation "θ₀" => (1-k.θ)

def fullScore (p w : ℝ) :=
  letI : Nonempty (Fin F.count) := Six.Label.nonempty_of_law (prior x k F 0)
  Gaussian.score ((μ).prod γ) (paired (M₀ w) L) (X ∘ Prod.fst) (p+k.θ) θ₀

theorem selected_left (a : Fin F.dimV) : Sum.inr a ∉ J := by
  simp [selected]

theorem selected_power {p : ℝ} (q : Fin F.dimK → ℝ) (hp : ∀ i ∈ S, q i = p) :
    ∀ a ∈ J, terminalQ x F q a = p := by
  intro a ha
  obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp ha
  exact hp i hi

set_option maxHeartbeats 650000 in
theorem clean_score {p ξ τ : ℝ} (q : Fin F.dimK → ℝ)
    (hq : ∀ i, 0 ≤ q i) (hp : ∀ i ∈ S, q i = p) (hp' : 0 ≤ p)
    (hg : 0 < v.g) (hθ : 0 < k.θ) (ht : k.θ < τ) (ht' : τ < 1)
    (hξ : 0 < ξ) (hξ' : ξ < 1) (hx : v.g*v.r ≤ 1)
    (hJ : i.J = bU x k F s 1 - bU x k F s (1+ξ))
    (hD : i.D₁ = ∫ y, deviation x k F s 1 y ∂PilotCharge.law x k F)
    (hres : i.D₁ ≤ k.res * Comparison.residual v i j)
    (hR : i.R = FramePilotRef.atHeat x F q τ - FramePilotRef.atHeat x F q 1 +
      2 * lateBonus x F τ 1)
    (h₀ : Physical x k F s h S p τ) (h₁ : Physical x k F s h S p 1) :
    fullScore x k F s h S p (1+ξ/4) ≤ scoreRate τ ξ k.res * M v i j := by
  let : Nonempty (Fin F.count) := Six.Label.nonempty_of_law (prior x k F 0)
  have hl := clean_side_meas x k F S
  have hm := clean_high_meas x k F S
  have hi := clean_high_lp x k F s h S
  have hd := charged_drop x F q J μ (p := p) (θ := k.θ) (t := τ) hl hm hi hq
    (selected_power x F S q hp) (selected_left x F S) hp' hθ.le ht ht'.le h₀ h₁
  rw [← hR] at hd
  have hu : 0 < 1+ξ/4 := by positivity
  have he := gain_bound x k F s h hθ hξ hξ' hx hu
  rw [trialGain,← full_entropy x k F s h S (ht.trans ht') (1+ξ/4)] at he
  exact score_bound b μ x k F s h hl hm (mean_meas x k F s h S (1+ξ/4)) hi
    (mean_lp x k F s h S (1+ξ/4)) (add_nonneg hp' hθ.le) (sub_pos.mpr ht)
    (show τ-k.θ ≤ 1-k.θ from sub_le_sub ht'.le le_rfl) hg hθ ht' hξ hξ' hx hJ hD hres (by ring) hd he

end Six.OutputError.Pilot
