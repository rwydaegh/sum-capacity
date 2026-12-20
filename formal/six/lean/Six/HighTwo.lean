import Six.HighWitness
import Six.HighCanonical
import Six.HighRows
import Six.CrossWeakPrice

/-! # The two original observations have the same price -/

noncomputable section
namespace Six.TerminalRows

open Comparison Comparison.TwoRows FrameClean FrameBridge FrameLabel PilotCharge
  Letters.Channel Frames FrameCov FrameParameters

variable {n : ℕ} (x y : Word n) (k : Constants) (v : Reference)
    (d : Planes.Decomposition (low x v.g) (low y v.g))
    {δ : ℝ} (hv : Valid v δ) (a₁ a₂ : ℝ)
    {t : Scales k v}
    (T : Table t x d (width k v.g) false) (U : Table t y d (width k v.g) true)
    (i j : Row) (b : Heats)
    (u : ℝ) (hu : 0 ≤ u) (hu' : k.θ + u < 1)
    (A : T.PilotDraw) (B : U.PilotDraw)

local notation "f" => common x y k v d
local notation "p₁" => assign (t := t) (x := x) (d := d) (w := width k v.g) (j := false) u hv hu hu'.le (priced T b i)
local notation "p₂" => assign (t := t) (x := y) (d := d) (w := width k v.g) (j := true) u hv hu hu'.le (priced U b j)
local notation "i₁" => FrameResidual.measure T U a₁ hv.hg p₁
local notation "i₂" => FrameResidual.measure U T a₂ hv.hg p₂
local notation "r₁" => firstRow x y k v d hv a₁ T i₁
local notation "r₂" => secondRow x y k v d hv a₂ U i₂
local notation "K" => HighShared.price k b t.W

set_option maxHeartbeats 600000 in
theorem own_trials (ha₁ : a₁^2 = v.g) (ha₂ : a₂^2 = v.g)
    (hδ : t.δ ≤ 1) (hW : 1/t.r ≤ t.W) (hk : t.W*t.δ ≤ k.res)
    (hsmall : 64*3*v.g ≤ t.δ*t.r) (hpair : 32*3/t.r ≤ t.W)
    (hg : 3*v.g*(b.D+5) ≤ b.d/2) :
    HighShared.First d (width k v.g) false x v k b f r₁ r₂ K (A.law b) ∧
    HighShared.First d (width k v.g) true y v k b f r₂ r₁ K (B.law b) := by
  obtain ⟨R,S,hR,hS⟩ := paired_records x y k v d hv a₁ a₂ T U i j b u hu hu'
    ha₁ ha₂ hδ hW hk hsmall hpair
  exact ⟨T.original_trial R A.ξ b f hv hg rfl rfl A.joint A.known A.mean hR,
    U.original_trial S B.ξ b f hv hg rfl rfl B.joint B.known B.mean hS⟩

end Six.TerminalRows
