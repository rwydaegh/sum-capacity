import Six.SyncProbeAxes
import Six.SyncProbeHigh
import Six.SyncProbeTilt

/-! A finite disclosure can see the high block through the hot clock.
The independent first word is added only after the estimate. -/

noncomputable section
namespace Six.SyncProbe

open Letters Letters.Channel Letters.Entropy Letters.InformationDerivative
  MeasureTheory ProbabilityTheory Label Real Finset
open scoped RealInnerProductSpace Classical

variable {ι κ α : Type} [Fintype ι] [Fintype κ] [Fintype α] {n m : ℕ}

open SyncJoin Sync FineDiagonal ShiftLaw
variable (s : Setup n m) (lam w : ℝ) (X Z : Word (n+m))
    {K C δ β r : ℝ}

local notation "E" => SyncLabel.power s.L Z
local notation "W" => Setup.highLoss n m Z
local notation "V" => sndMap n m ∘ Z.X
local notation "B" => SyncLabel.displacement s.L Z
local notation "k" => s.directHeat lam w
local notation "d" => s.oppositeHeat lam w

theorem high_loss_eq : W = Dhigh V 1.6 Z.p :=
  marginal_D Z.p V (by norm_num)

theorem high_loss_nn : 0 ≤ W := by
  rw [high_loss_eq]
  exact Dhigh_nn _ _ _ (by norm_num)

theorem receiver_info (hC : 0 < C) (hβ : 2*C ≤ β)
    (hk : ∀ i, 0 < (k) i) (ho : ∀ i, 0 < (d) i)
    (hl : ∀ i, (k) (Fin.castAdd m i) ≤ C*(d) (Fin.castAdd m i)*s.a i)
    (hh : Nonempty (Fin m) → highDirect s lam w ≤ C*exp w)
    (l : Split Z.p α) :
    (l.leftProd X.p).outputInfo (test s lam w β X Z) ≤
      (C/β * E + 3*C/β * W) + 3*C/β * l.inputInfo := by
  have hp : 0 < β := lt_of_lt_of_le (by positivity) hβ
  let τ := if Nonempty (Fin m) then highTime s lam w β else β/C
  have hh' : 1.6 ≤ τ ∧ 3/(1+τ) ≤ 3*C/β := by
    by_cases hm : Nonempty (Fin m)
    · rw [show τ = highTime s lam w β from ite_eq_left hm]
      exact high_time s lam w β hC hβ (hh hm)
    rw [show τ = β/C from ite_eq_right hm]
    have h₀ : 2 ≤ β/C := (le_div_iff₀ hC).mpr hβ
    refine ⟨by linarith only [h₀],(div_le_div_iff₀ (by linarith only [h₀]) hp).mpr ?_⟩
    rw [mul_add,mul_one,mul_assoc (3:ℝ) C,mul_div_cancel₀ _ hC.ne']
    linarith only [hC]
  have hτ : highCenters V (highTime s lam w β) = highCenters V τ := by
    funext j
    ext i
    rw [show τ = highTime s lam w β from ite_eq_left (show Nonempty (Fin m) from ⟨i⟩)]
  obtain ⟨ht,hu⟩ := hh'
  have hw : l.outputInfo (highCenters V (highTime s lam w β)) ≤
      3*C/β * (W + l.inputInfo) := by
    have hi := (l.outputInfo_nonneg V).trans (l.outputInfo_le_inputInfo V)
    rw [high_loss_eq,hτ]
    exact (high_info l V _ ht).trans (mul_le_mul_of_nonneg_right hu
      (add_nonneg (Dhigh_nn _ _ _ (by norm_num)) hi))
  have he : energy Z.p (lowTest s lam w β Z) ≤ C/β * E :=
    low_power s lam w β Z hp hC hk ho hl
  rw [split_test]
  refine (l.outputInfo_add_le X.p _ _).trans ?_
  rw [test_blocks]
  refine (stack_info _ _ l).trans ?_
  exact (add_le_add hw he).trans_eq (by ring)

end Six.SyncProbe
