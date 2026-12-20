import Six.TerminalPilot
import Six.TerminalRefine
import Six.FrameResidual

/-!
# The cost of the pilot and the information on the conditional mean

At variance θ + T the pilot lies between the first reading and the
unit-variance reading. The same posterior table determines both the
information at the later heat and the loss of the pilot divergence.
-/

noncomputable section
namespace Six.TerminalRows

open Real Comparison Comparison.TwoRows FrameClean FrameBridge FrameLabel PilotCharge
  Letters.Channel Frames FrameCov FrameParameters Filter
open scoped Topology

/-- Only the observation comparisons before accounting for the pilot.
The three conditional information estimates are derived separately. -/
structure Core (k : Constants) (v : Reference) (f : Frame) (i j : Row)
    (b : Heats) (o : Observation) : Prop where
  heat : o.ψ₀ ≤ o.ψ + referenceError k v o
  κ_nonneg : 0 ≤ o.κ
  sine_nonneg : ∀ l, 0 ≤ o.sineSq l
  sine_le : ∀ l, o.sineSq l ≤ 1
  sine_sum : ∑ l, o.sineSq l = f.B
  moment_nonneg : ∀ l, 0 ≤ o.moment l
  sync : ∃ K ≥ 0,
    o.ψ - (j.n+f.nE)*log (b.q+b.d) - b.q/(b.q+b.d)*(o.highEnergy/b.q-(j.n+f.nE)) ≤
      o.terminalInfo - o.pilotLoss - (1-k.ε)/(v.p+k.θ)*o.hotLoss +
        k.lam*(v.g*j.T+j.EL) + K*o.covSq - k.c*o.highLoss ∧
    K*o.covSq ≤ k.C₁*(k.γ*√v.g*f.u + v.g^2*(j.eB+k.θ*f.B))
  high_degrade : b.highNoise ≤ 2 → j.G ≤ o.highLoss
  hot_degrade : b.H ≤ b.D-k.θ → b.H ≤ b.D → b.H ≤ b.D/scaleB k v b →
    b.H ≤ b.D/scaleE v b → i.TD ≤ o.hotLoss
  terminal_degrade : 1+3*b.ξ ≤ (1+b.ξend)*scaleB k v b →
    1+3*b.ξ ≤ (1+b.ξend)*scaleE v b → o.terminalInfo ≤ o.meanInfo

section Terminal

variable {n : ℕ} {k : Constants} {v : Reference} {t : Scales k v}
    {P Q : Space n →ₗ[ℝ] Space n} {x : Word n}
    {d : Planes.Decomposition P Q} {w : ℝ} {j : Bool}
    (T : Table t x d w j) (u : ℝ) {δ : ℝ}
    (hv : Valid v δ) (hu : 0 ≤ u) (hu' : k.θ + u ≤ 1)

local notation "F" => design d w j x v
local notation "τ" => k.θ + u
local notation "L" => FramePilotRef.loss x d w j v

def charge := L (τ) - L 1 + 2 * lateBonus x F (τ) 1

include hv hu hu' in
theorem charge_nonneg (hθ : 0 < k.θ) : 0 ≤ charge (x := x) (d := d) (w := w) (j := j) (v := v) (k := k) u := by
  have ht := add_pos_of_pos_of_nonneg hθ hu
  have h₁ := FramePilotRef.loss_anti x d w j v hv (Set.mem_Ioi.mpr ht)
    (Set.mem_Ioi.mpr one_pos) hu'
  exact add_nonneg (sub_nonneg.mpr h₁) (mul_nonneg zero_le_two
    ((lateBonus_bounds x k F ht hu').1 1))

def assign (i : Row) : Row :=
  { i with
    R := charge (x := x) (d := d) (w := w) (j := j) (v := v) (k := k) u
    hR := charge_nonneg (x := x) (d := d) (w := w) (j := j) u hv hu hu' t.θ_pos }

variable (f : Frame) (i z : Row) (b : Heats)

def fill (h : PilotCharge.Record x k (design d w j x v) T.s v i z) (o : Observation) : Observation :=
  { o with
    meanInfo := trialMean x k F T.s h u b
    shiftedInfo := midInfo x k F T.s (τ) (1+b.ξ)
    shiftedLoss := (averagedLoss x k F T.s h u (1+b.ξ)).toReal
    pilotLoss := L (τ)
    sideInfo := 2 * lateBonus x F (τ) 1 }

include hv hu hu' in
theorem restore (h : PilotCharge.Record x k (design d w j x v) T.s v i z) (o : Observation)
    (hplus : i.Dplus = L 1) (hD : i.D₁ = T.dev 1)
    (hU : i.bU = T.cleanInfo 1) (hJ : i.J = T.cleanInfo 1 - T.cleanInfo (1+b.ξ))
    (hR : i.R = charge (x := x) (d := d) (w := w) (j := j) (v := v) (k := k) u)
    (heq : trialInfo x k F T.s h u (1+b.ξ) = midInfo x k F T.s (τ) (1+b.ξ))
    (c : Core k v f i z b (fill T u i z b h o)) :
    SyncFacts k v f i z b (fill T u i z b h o) := by
  have ht := add_pos_of_pos_of_nonneg t.θ_pos hu
  have hθτ := le_add_of_nonneg_right (a := k.θ) hu
  have hc := terminal_cost x k F T.s h u b hD
  dsimp only at hc
  rw [heq] at hc
  refine ⟨c.heat,c.κ_nonneg,c.sine_nonneg,c.sine_le,c.sine_sum,c.moment_nonneg,
    c.sync,c.high_degrade,c.hot_degrade,c.terminal_degrade,hc.2.2,hc.1,hc.2.1,?_,?_,?_,?_⟩
  · rw [hJ,hU,sub_sub_cancel]
    exact midInfo_le_bU x k F T.s ht hu' T.hw T.hp _
  · rw [hU]
    exact midInfo_chain x k F T.s t.θ_pos hθτ T.hw T.hp (le_add_of_nonneg_right b.ξ_pos.le)
  · rw [hplus]
    exact FramePilotRef.loss_anti x d w j v hv (Set.mem_Ioi.mpr ht) (Set.mem_Ioi.mpr one_pos) hu'
  · rw [hplus,hR]
    rfl

end Terminal
end Six.TerminalRows
