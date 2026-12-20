import Six.MeanDegradeFrame
import Six.MeanDegradePaths
import Six.WeakPaths

/-! Resolve the terminal requirements for both receivers of the weak
transport construction. All four endpoint statistics come from the
chosen experiments on the two words. -/

noncomputable section
namespace Six.MeanDegrade

open Real Comparison Comparison.TwoRows FrameClean FrameBridge FrameLabel PilotCharge
  Letters.Channel Frames FrameCov FrameParameters TerminalRows

variable {n : ℕ} (x y : Word n) (k : Constants) (v : Reference)
    (d : Planes.Decomposition (low x v.g) (low y v.g))
    {δ : ℝ} (hv : Valid v δ) (a₁ a₂ : ℝ)
    {t : Scales k v}
    (T : Table t x d (width k v.g) false) (U : Table t y d (width k v.g) true)
    (i j : Row) (b : Heats) (m : Smoothing k b)
    (u : ℝ) (hu : 0 ≤ u) (hu' : k.θ + u < 1)

local notation "f" => common x y k v d
local notation "p₁" => assign (t := t) (x := x) (d := d) (w := width k v.g) (j := false) u hv hu hu'.le (priced T b i)
local notation "p₂" => assign (t := t) (x := y) (d := d) (w := width k v.g) (j := true) u hv hu hu'.le (priced U b j)
local notation "i₁" => FrameResidual.measure T U a₁ hv.hg p₁
local notation "i₂" => FrameResidual.measure U T a₂ hv.hg p₂
local notation "r₁" => firstRow x y k v d hv a₁ T i₁
local notation "r₂" => secondRow x y k v d hv a₂ U i₂

theorem paths (h₁ : Needed T U u f r₁ r₂ b m) (h₂ : Needed U T u f r₂ r₁ b m) :
    TerminalRows.Path T u f r₁ r₂ b m ∧ TerminalRows.Path U u f r₂ r₁ b m :=
  ⟨path T U u f r₁ r₂ b m hv rfl rfl (energy₂ x y k v d hv a₂ U i₂ b) h₁,
    path U T u f r₂ r₁ b m hv rfl rfl (energy₁ x y k v d hv a₁ T i₁ b) h₂⟩

theorem changes
    (first : WeakNoise.Trials x y k v d false a₁ b f r₁ r₂ u
      (observedLow x d (width k v.g) false v (b.D+4) 1))
    (second : WeakNoise.Trials x y k v d true a₂ b f r₂ r₁ u
      (observedLow y d (width k v.g) true v (b.D+4) 1))
    (output₁ : FrameResidual.Output k v f r₁ r₂) (output₂ : FrameResidual.Output k v f r₂ r₁)
    (h₁ : Needed T U u f r₁ r₂ b m) (h₂ : Needed U T u f r₂ r₁ b m) :
    TerminalRows.Changes x y k v d hv a₁ a₂ T U i j b m u hu hu' := by
  obtain ⟨l,r⟩ := paths x y k v d hv a₁ a₂ T U i j b m u hu hu' h₁ h₂
  exact ⟨first,second,output₁,output₂,l,r⟩

end Six.MeanDegrade
