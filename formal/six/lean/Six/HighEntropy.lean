import Six.HighPrepared
import Six.HighSeed

/-! # The two entropy estimates that remain after the measured couplings -/

noncomputable section
namespace Six.TerminalRows

open Comparison Comparison.TwoRows FrameClean FrameBridge FrameLabel PilotCharge
  Letters.Channel Frames FrameCov FrameParameters

variable {n : ℕ} (x y : Word n) (k : Constants) (v : Reference)
    (d : Planes.Decomposition (low x v.g) (low y v.g))
    {δ : ℝ} (hv : Valid v δ) (a₁ a₂ : ℝ)
    {t : Scales k v}
    (T : Table t x d (width k v.g) false) (U : Table t y d (width k v.g) true)
    (b : Heats)
    (u : ℝ) (hu : 0 ≤ u) (hu' : k.θ + u < 1)
    (A : T.PilotDraw) (B : U.PilotDraw)

local notation "f" => common x y k v d
local notation "L₁" => read₁ x y k v d hv a₁ T U b u hu hu'
local notation "L₂" => read₂ x y k v d hv a₂ T U b u hu hu'
local notation "K" => HighShared.price k b t.W

/-- The free entries of each row are the two errors, the weak minimum
and the cost assigned to the low coordinates. -/
def Entropy (m : Smoothing k b) : Prop :=
  ∃ e₁ e₂ : ℝ, ∀ i j : Row,
    (L₁ i).T = A.cost b → (L₂ j).T = B.cost b →
    (L₁ i).err = e₁ → (L₂ j).err = e₂ →
    (L₁ i).EL = v.g*(1+v.p)*allowance v k f (L₁ i) (L₂ j) →
    (L₂ j).EL = v.g*(1+v.p)*allowance v k f (L₂ j) (L₁ i) →
    FrameResidual.Output k v f (L₁ i) (L₂ j) ∧ FrameResidual.Output k v f (L₂ j) (L₁ i) ∧
    (B.Joined b f (L₂ j) (L₁ i) → Path T u f (L₁ i) (L₂ j) b m) ∧
    (A.Joined b f (L₁ i) (L₂ j) → Path U u f (L₂ j) (L₁ i) b m)

set_option maxHeartbeats 800000 in
theorem changes_of_entropy (m : Smoothing k b)
    (ha₁ : a₁^2 = v.g) (ha₂ : a₂^2 = v.g)
    (hc : Capped v.g 8 x y)
    (hδ : t.δ ≤ 1) (hW : 1/t.r ≤ t.W) (hk : t.W*t.δ ≤ k.res)
    (hsmall : 64*3*v.g ≤ t.δ*t.r) (hpair : 32*3/t.r ≤ t.W)
    (hg : 3*v.g*(b.D+5) ≤ b.d/2)
    (hfit : K+(b.D-1)/(1-(k.θ+u))+(1+v.g*v.r)*k.res ≤ k.low)
    (hweak : 2*(1+k.ε⁻¹)*(1+(b.D+19)/(b.d/2))*CrossWeak.price b K ≤ k.weak)
    (h : Entropy x y k v d hv a₁ a₂ T U b u hu hu' A B m) :
    ∃ i j : Row, Changes x y k v d hv a₁ a₂ T U i j b m u hu hu' := by
  obtain ⟨e₁,e₂,he⟩ := h
  obtain ⟨i,j,hi,hj,hi',hj',hl,hr⟩ := choose_costs x y k v d hv a₁ a₂ T U b u hu hu'
    (A.cost b) (B.cost b) e₁ e₂
  obtain ⟨ho₁,ho₂,hp₁,hp₂⟩ := he i j hi hj hi' hj' hl hr
  exact ⟨i,j,changes_of_paths x y k v d hv a₁ a₂ T U i j b u hu hu' A B m
    ha₁ ha₂ hc hδ hW hk hsmall hpair hg hfit hweak hi hj hl hr ho₁ ho₂ hp₁ hp₂⟩

end Six.TerminalRows
