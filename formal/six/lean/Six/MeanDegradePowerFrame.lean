import Six.MeanDegradePower

/-! The two readings of the amplitude path use the opposite
sender's frame moments, regardless of the sign of the gain. -/

noncomputable section
namespace Six.MeanDegrade

open MeasureTheory ProbabilityTheory Letters.Channel Real FrameBridge Frames
  Comparison Comparison.TwoRows FrameLabel Finset FrameClean EntranceReal EntranceReal.Stop
  FrameCov AngleTerminal
open scoped ENNReal Classical RealInnerProductSpace

variable {n : ℕ} (x y : Word n) (k : Constants) (v : Reference)
    (d : Planes.Decomposition (low x v.g) (low y v.g))
    {δ : ℝ} (hv : Valid v δ) (a : ℝ) {t : Scales k v}
    {T : Table t x d (width k v.g) false} {U : Table t y d (width k v.g) true}
    (i : Row) (b : Heats) {c : ℝ}
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

local notation "w" => width k v.g
local notation "f" => common x y k v d
local notation "r" => firstRow x y k v d hv a T i
local notation "z" => secondRow x y k v d hv a U i

theorem power₁ (D : T.PilotDraw) (F : Ω → Space (pilotSize d w true + highSize d w true))
    (hf : Measurable F) (hi : MemLp F 2 μ) (hc : c^2 = 1) :
    (replacement D b F c y hf hi).Power (assigned d w true) (FrameLabel.direct d w true) k v f r := by
  refine replacement_power D b F c y hf hi f r hv hc ?_ ?_ ?_ rfl
  · rw [Fintype.card_coe,active_card]
    rfl
  · have hh := active_sum d w false (fun u _ => axisPower x u)
    simp only [Bool.not_false,Bool.false_eq_true,ite_false] at hh
    exact congrArg (fun p => p-(r).n*PhasePrice.P0 v.g v.s) hh
  · exact congrArg (fun p => v.g*p-(f).nE*v.z) (shared_power x d w false).symm

theorem power₂ (D : U.PilotDraw) (F : Ω → Space (pilotSize d w false + highSize d w false))
    (hf : Measurable F) (hi : MemLp F 2 μ) (hc : c^2 = 1) :
    (replacement D b F c x hf hi).Power (assigned d w false) (FrameLabel.direct d w false) k v f z := by
  refine replacement_power D b F c x hf hi f z hv hc ?_ ?_ ?_ rfl
  · rw [Fintype.card_coe,active_card]
    rfl
  · have hh := active_sum d w true (fun _ u => axisPower y u)
    simp only [Bool.not_true,ite_true] at hh
    exact congrArg (fun p => p-(z).n*PhasePrice.P0 v.g v.s) hh
  · exact congrArg (fun p => v.g*p-(f).nE*v.z) (shared_power y d w true).symm

end Six.MeanDegrade
