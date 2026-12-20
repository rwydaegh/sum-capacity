import Six.OutputSecondCancel
import Six.OutputErrorSide

/-! The low reference moment of a signed sum in either frame. -/

noncomputable section
namespace Six.OutputSecond

open Letters.Channel PilotCharge FrameLabel FramePilotRef Comparison Real Finset
  Frames FrameCov FrameClean TerminalRows PhasePrice MeasureTheory
open scoped Classical RealInnerProductSpace

variable {n : ℕ} (x y : Word n) {P Q : Space n →ₗ[ℝ] Space n}
    (d : Planes.Decomposition P Q) (w : ℝ) (j : Bool) (v : Reference)
    {δ : ℝ}

local notation "F" => design d w j y v
local notation "axes" => terminalAxes y F
local notation "L" => lowSet y d w j v

def lowExcess := measuredPower x d w j false false - k₀ d w * v.p

def lowRef := (k₀ d w : ℝ) * log (KL v.g v.p) +
  (lowExcess x d w (!j) v + v.g * lowExcess y d w j v)/KL v.g v.p

theorem same_low :
    measuredPower x d w (!j) false false = measuredPower x d w j false false := by
  refine sum_congr rfl fun i _ => ?_
  by_cases h : tag d w i = (false,false)
  · have hh := common_axis d w i (by rw [h])
    cases j <;> simp only [Bool.not_false,Bool.not_true,FrameCleanRef.direct_false] <;>
      simp [FrameLabel.direct, hh]
  · simp only [ite_eq_right h]

private theorem regroup {α : Type} (I : Finset α) (X Y : α → ℝ)
    (g p : ℝ) (h : 0 < KL g p) :
    (∑ i ∈ I, (log (KL g p) + (X i + g * Y i + g)/KL g p - 1)) =
      I.card * log (KL g p) +
        (((∑ i ∈ I, X i) - I.card * p) + g * ((∑ i ∈ I, Y i) - I.card * p))/KL g p := by
  simp only [sum_sub_distrib,sum_add_distrib,← sum_div,← mul_sum,sum_const,nsmul_eq_mul]
  field_simp
  unfold KL CL
  ring

theorem received_cross (a : ℝ) (ha : a^2 = v.g) (hv : Valid v δ) :
    cross (x.join y a) axes L v.g (KL v.g v.p) = lowRef x y d w j v := by
  have he (i) : HeatBlocks.energy axes (x.join y a).p (x.join y a).X i =
      axisPower x ((axes) i) + v.g * axisPower y ((axes) i) := by
    rw [← ha, ← FrameOutput.join_axis, axisPower_sum]
    rfl
  have hp : 0 < KL v.g v.p := by
    have := hv.hg
    have := hv.hp
    unfold KL CL
    positivity
  unfold cross
  simp_rw [he]
  refine (sum_low y d w j v (fun z => log (KL v.g v.p) +
    (axisPower x z + v.g * axisPower y z + v.g)/KL v.g v.p - 1)).trans ?_
  rw [lowRef,lowExcess,lowExcess,same_low]
  unfold measuredPower
  let I := univ.filter (fun i => tag d w i = (false,false))
  have hi : k₀ d w = I.card := (card_filter _ _).symm
  rw [← sum_filter,← sum_filter,← sum_filter, hi]
  exact regroup I (fun i => axisPower x (FrameLabel.direct d w j i))
    (fun i => axisPower y (FrameLabel.direct d w j i)) _ _ hp

end Six.OutputSecond
