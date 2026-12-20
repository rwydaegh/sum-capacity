import Six.OutputSecondRows
import Six.WeakPaths

noncomputable section
namespace Six.OutputSecond

open Letters.Channel PilotCharge FrameLabel FramePilotRef Comparison Real
  Frames FrameCov FrameClean TerminalRows PhasePrice FrameBridge

section Both

variable {n : ℕ} (x y : Word n) (k : Constants) (v : Reference)
    (d : Planes.Decomposition (low x v.g) (low y v.g))
    {δ : ℝ} (hv : Valid v δ) (a₁ a₂ : ℝ)
    {t : Scales k v}
    (T : Table t x d (width k v.g) false) (U : Table t y d (width k v.g) true)
    (i j : Row) (b : Heats)
    (u : ℝ) (hu : 0 ≤ u) (hu' : k.θ + u < 1)

local notation "ww" => width k v.g
local notation "f" => common x y k v d
local notation "p₁" => assign (t := t) (x := x) (d := d) (w := ww) (j := false) u hv hu hu'.le (priced T b i)
local notation "p₂" => assign (t := t) (x := y) (d := d) (w := ww) (j := true) u hv hu hu'.le (priced U b j)
local notation "i₁" => FrameResidual.measure T U a₁ hv.hg p₁
local notation "i₂" => FrameResidual.measure U T a₂ hv.hg p₂
local notation "r₁" => firstRow x y k v d hv a₁ T i₁
local notation "r₂" => secondRow x y k v d hv a₂ U i₂

set_option maxHeartbeats 650000 in
theorem outputs (hβα : v.β ≤ v.α) (hs : 6*√v.g ≤ k.θ) (hθ : k.θ ≤ 1/2)
    (hw : ww ≤ 1) (ha₁ : a₁^2 = v.g) (ha₂ : a₂^2 = v.g)
    (h₁ : Inputs (j := true) T U a₁ f r₁ r₂ u) (h₂ : Inputs (j := false) U T a₂ f r₂ r₁ u) :
    FrameResidual.Output k v f r₁ r₂ ∧ FrameResidual.Output k v f r₂ r₁ := by
  have hp₁ : (r₁).mom.pp = activeExcess x d ww false v := by
    rw [activeExcess, FramePilotRef.first_power x y v d]
    exact (moments₁ x y k v d a₁ (input₁ x y k v d a₁ (filled₁ x y k v d hv a₁ T i₁) hv T.disclosure)).1
  have hp₂ : (r₂).mom.pp = activeExcess y d ww true v := by
    rw [activeExcess, FramePilotRef.second_power x y v d]
    exact (moments₂ x y k v d a₂ (input₂ x y k v d a₂ (filled₂ x y k v d hv a₂ U i₂) hv U.disclosure)).1
  have hl₁ : (r₁).mom.l = lowExcess x d ww false v := by
    rw [lowExcess, FramePilotRef.first_power x y v d, (common_power x y d ww false).1]
    rfl
  have hl₂ : (r₂).mom.l = lowExcess y d ww true v := by
    rw [lowExcess, FramePilotRef.second_power x y v d, (common_power x y d ww false).2]
    rfl
  have hd₁ := (loss₁ x y k v d a₁ (input₁ x y k v d a₁ i₁ hv T.disclosure) hv).symm
  have hd₂ := (loss₂ x y k v d a₂ (input₂ x y k v d a₂ i₂ hv U.disclosure) hv).symm
  exact ⟨output (j := true) T U a₁ f r₁ r₂ u hv hβα hs hθ hw ha₁ hu hu' rfl rfl rfl rfl rfl rfl
    hp₁ hp₂ hl₁ hl₂ rfl rfl hd₁ hd₂ rfl rfl rfl rfl h₁,
    output (j := false) U T a₂ f r₂ r₁ u hv hβα hs hθ hw ha₂ hu hu' rfl rfl rfl rfl rfl rfl
    hp₂ hp₁ hl₂ hl₁ rfl rfl hd₂ hd₁ rfl rfl rfl rfl h₂⟩

end Both
end Six.OutputSecond

