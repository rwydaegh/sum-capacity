import Six.WeakPaths

/-! # Choosing the entries of the two measured rows

The residual and the low charge are fixed before the weak cost
is assigned. The two rows therefore require no fixed point.
-/

noncomputable section
namespace Six.TerminalRows

open Comparison Comparison.TwoRows FrameClean FrameBridge FrameLabel PilotCharge
  Letters.Channel Frames FrameCov FrameParameters

def initialRow (cost lowCost error : ℝ) : Row where
  n := 0
  mom := ⟨0,0,0,0,0,0⟩
  Y := 0
  O := 0
  D := 0
  Dplus := 0
  Dstar := 0
  D₁ := 0
  G := 0
  J := 0
  R := 0
  bU := 0
  info := 0
  err := error
  eB := 0
  TD := 0
  T := cost
  EL := lowCost
  hn := le_rfl
  hD := le_rfl
  hDstar := le_rfl
  hG := le_rfl
  hJ := le_rfl
  hR := le_rfl
  heB := le_rfl
  hTD := le_rfl

variable {n : ℕ} (x y : Word n) (k : Constants) (v : Reference)
    (d : Planes.Decomposition (low x v.g) (low y v.g))
    {δ : ℝ} (hv : Valid v δ) (a₁ a₂ : ℝ)
    {t : Scales k v}
    (T : Table t x d (width k v.g) false) (U : Table t y d (width k v.g) true)
    (b : Heats) (u : ℝ) (hu : 0 ≤ u) (hu' : k.θ + u < 1)

local notation "f" => common x y k v d


def read₁ (i : Row) : Row :=
  firstRow x y k v d hv a₁ T (FrameResidual.measure T U a₁ hv.hg
    (assign (t := t) (x := x) (d := d) (w := width k v.g) (j := false) u hv hu hu'.le (priced T b i)))

def read₂ (j : Row) : Row :=
  secondRow x y k v d hv a₂ U (FrameResidual.measure U T a₂ hv.hg
    (assign (t := t) (x := y) (d := d) (w := width k v.g) (j := true) u hv hu hu'.le (priced U b j)))

local notation "A" => read₁ x y k v d hv a₁ T U b u hu hu'
local notation "B" => read₂ x y k v d hv a₂ T U b u hu hu'

theorem same_allowance (v₀ : Reference) (k₀ : Constants) (f₀ : Frame)
    (l r i j : Row) (ha : l.TD = i.TD) (hb : l.R = i.R)
    (hc : l.eB = i.eB) (hd : r.eB = j.eB) (he : l.Dstar = i.Dstar)
    (hf : r.Dstar = j.Dstar) :
    allowance v₀ k₀ f₀ l r = allowance v₀ k₀ f₀ i j := by
  unfold allowance Comparison.residual
  rw [ha,hb,hc,hd,he,hf]

theorem fixed₁ (i j : Row) : (A i).TD = (A j).TD ∧ (A i).R = (A j).R ∧
    (A i).eB = (A j).eB ∧ (A i).Dstar = (A j).Dstar := by
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem fixed₂ (i j : Row) : (B i).TD = (B j).TD ∧ (B i).R = (B j).R ∧
    (B i).eB = (B j).eB ∧ (B i).Dstar = (B j).Dstar := by
  exact ⟨rfl,rfl,rfl,rfl⟩

set_option maxHeartbeats 600000 in
theorem choose_costs (c₁ c₂ e₁ e₂ : ℝ) :
    ∃ i j : Row,
      (A i).T = c₁ ∧ (B j).T = c₂ ∧ (A i).err = e₁ ∧ (B j).err = e₂ ∧
      (A i).EL = v.g*(1+v.p)*allowance v k f (A i) (B j) ∧
      (B j).EL = v.g*(1+v.p)*allowance v k f (B j) (A i) := by
  let l := A (initialRow 0 0 0)
  let r := B (initialRow 0 0 0)
  let i := initialRow c₁ (v.g*(1+v.p)*allowance v k f l r) e₁
  let j := initialRow c₂ (v.g*(1+v.p)*allowance v k f r l) e₂
  obtain ⟨a₁',b₁',c₁',d₁'⟩ := fixed₁ x y k v d hv a₁ T U b u hu hu' (initialRow 0 0 0) i
  obtain ⟨a₂',b₂',c₂',d₂'⟩ := fixed₂ x y k v d hv a₂ T U b u hu hu' (initialRow 0 0 0) j
  have hh := same_allowance v k f l r (A i) (B j) a₁' b₁' c₁' c₂' d₁' d₂'
  have hg := same_allowance v k f r l (B j) (A i) a₂' b₂' c₂' c₁' d₂' d₁'
  refine ⟨i,j,rfl,rfl,rfl,rfl,?_,?_⟩
  · rw [← hh]
    rfl
  · rw [← hg]
    rfl

end Six.TerminalRows
