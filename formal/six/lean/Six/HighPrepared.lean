import Six.HighTwoJoined
import Six.HighBoth

/-! # The output estimates and the two entropy paths suffice -/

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

set_option maxHeartbeats 800000 in
theorem changes_of_paths (m : Smoothing k b)
    (ha₁ : a₁^2 = v.g) (ha₂ : a₂^2 = v.g)
    (hc : Capped v.g 8 x y)
    (hδ : t.δ ≤ 1) (hW : 1/t.r ≤ t.W) (hk : t.W*t.δ ≤ k.res)
    (hsmall : 64*3*v.g ≤ t.δ*t.r) (hpair : 32*3/t.r ≤ t.W)
    (hg : 3*v.g*(b.D+5) ≤ b.d/2)
    (hfit : K+(b.D-1)/(1-(k.θ+u))+(1+v.g*v.r)*k.res ≤ k.low)
    (hweak : 2*(1+k.ε⁻¹)*(1+(b.D+19)/(b.d/2))*CrossWeak.price b K ≤ k.weak)
    (ht₁ : (r₁).T = A.cost b) (ht₂ : (r₂).T = B.cost b)
    (he₁ : (r₁).EL = v.g*(1+v.p)*allowance v k f r₁ r₂)
    (he₂ : (r₂).EL = v.g*(1+v.p)*allowance v k f r₂ r₁)
    (hout₁ : FrameResidual.Output k v f r₁ r₂) (hout₂ : FrameResidual.Output k v f r₂ r₁)
    (hp₁ : B.Joined b f r₂ r₁ → Path T u f r₁ r₂ b m)
    (hp₂ : A.Joined b f r₁ r₂ → Path U u f r₂ r₁ b m) :
    Changes x y k v d hv a₁ a₂ T U i j b m u hu hu' := by
  obtain ⟨hl,hr⟩ := both_trials x y k v d hv a₁ a₂ T U i j b u hu hu' A B
    ha₁ ha₂ hc hδ hW hk hsmall hpair hg hfit hweak ht₁ ht₂ he₁ he₂
  obtain ⟨ha,hb⟩ := joined_trials x y k v d hv a₁ a₂ T U i j b u hu hu' A B
    ha₁ ha₂ hδ hW hk hsmall hpair hg hfit
  exact ⟨hl,hr,hout₁,hout₂,hp₁ hb,hp₂ ha⟩

end Six.TerminalRows
