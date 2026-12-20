import Six.HighTwo
import Six.CrossWeakBoth
import Six.WeakPartnerReal

/-! # The weak comparisons given both own trials and terminal costs -/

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
    (u : ℝ)
    (A : T.PilotDraw) (B : U.PilotDraw)

local notation "f" => common x y k v d
local notation "K" => HighShared.price k b t.W

set_option maxHeartbeats 600000 in
include hv in
theorem wire (ha₁ : a₁^2 = v.g) (ha₂ : a₂^2 = v.g)
    (hc : Capped v.g 8 x y)
    (hg : 3*v.g*(b.D+5) ≤ b.d/2)
    (hfit : K+(b.D-1)/(1-(k.θ+u))+(1+v.g*v.r)*k.res ≤ k.low)
    (hweak : 2*(1+k.ε⁻¹)*(1+(b.D+19)/(b.d/2))*CrossWeak.price b K ≤ k.weak)
    (ht₁ : i.T = A.cost b) (ht₂ : j.T = B.cost b)
    (he₁ : i.EL = v.g*(1+v.p)*allowance v k f i j)
    (he₂ : j.EL = v.g*(1+v.p)*allowance v k f j i)
    (hd₁ : i.D = WeakNoise.D x y k v d false a₁)
    (hd₂ : j.D = WeakNoise.D x y k v d true a₂)
    (hg₁ : i.G = T.disclosure.experiment.G k v (highAxis d (width k v.g) false))
    (hg₂ : j.G = U.disclosure.experiment.G k v (highAxis d (width k v.g) true))
    (hl : HighShared.First d (width k v.g) false x v k b f i j K (A.law b))
    (hr : HighShared.First d (width k v.g) true y v k b f j i K (B.law b)) :
    WeakNoise.Trials x y k v d false a₁ b f i j u
      (observedLow x d (width k v.g) false v (b.D+4) 1) ∧
    WeakNoise.Trials x y k v d true a₂ b f j i u
      (observedLow y d (width k v.g) true v (b.D+4) 1) := by
  have hp := HighShared.price_nonneg k b t.W t.W_large
  have hx := T.original_high_partner (z := i) A.ξ b A.measurable A.coords hg₁
  have hy := U.original_high_partner (z := j) B.ξ b B.measurable B.coords hg₂
  exact ⟨CrossWeak.both x y k v b d true a₂ a₁ i j hv hg ha₂ ha₁ hc hd₂
    (τ := A.law b) (σ := B.law b) hl hr ht₁ ht₂ hy hp hfit hweak he₁,
    CrossWeak.both x y k v b d false a₁ a₂ j i hv hg ha₁ ha₂ hc hd₁
      (τ := B.law b) (σ := A.law b) hr hl ht₂ ht₁ hx hp hfit hweak he₂⟩

end Six.TerminalRows
