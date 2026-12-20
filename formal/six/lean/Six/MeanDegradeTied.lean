import Six.MeanDegradeReceiver
import Six.MeanDegradeActual
import Six.HighJoined
import Six.MeanDegradeReflect

/-! The two orientations of a physical plan enter the same receiver
comparison. The higher energy and loss always come from the sender
whose displacement was coupled. -/

noncomputable section
namespace Six.MeanDegrade

open MeasureTheory ProbabilityTheory Letters.Channel GaussianInputs Real
  Comparison Comparison.TwoRows FrameBridge FrameLabel FrameClean CrossWeak
  TerminalRows HeatBlocks SyncJoin SyncComplement PhasePrice
open scoped ENNReal Classical

def twice {n : ℕ} {k : Constants} {v : Reference} {t : Scales k v}
    {P Q : Space n →ₗ[ℝ] Space n} {x : Word n}
    {d : Planes.Decomposition P Q} {w : ℝ} {j : Bool}
    (T : Table t x d w j) : Table t x d w (!(!j)) := by
  cases j <;> exact T

variable {n : ℕ} {k : Constants} {v : Reference} {t : Scales k v}
    {P Q : Space n →ₗ[ℝ] Space n} {x y : Word n}
    {d : Planes.Decomposition P Q} {w : ℝ} {j : Bool}
    {T : Table t x d w j} (D : T.PilotDraw) (U : Table t y d w (!j))
    (b : Heats) (f : Frame) (i z : Row) (u : ℝ) (m : Smoothing k b)
    (c₀ : ℝ) (s : Setup (pilotSize d w (!j)) (highSize d w (!j)))
    {c : Base} {p : Margin c} (a : Accuracy p k.ε)

local notation "e" => T.disclosure.experiment
local notation "F" => design d w (!j) y v
local notation "r" => frameScale y d w (!j) v k b
local notation "Z" => physical D b s
local notation "X" => input y k F U.s r
local notation "L" => lowSet y d w (!j) v
local notation "M" => selected y d w (!j) v
local notation "R" => FramePilotRef.powerAt y d w (!j) v (FramePilotRef.power d w (!j) v)
local notation "g" => noises d w (!j) k v b
local notation "mx" => max (κ k v b) (v.g*CL v.p)
local notation "S" => slots d w (!j)
local notation "JPlan" => CostLow.Joined (T.originalBase b)
  (T.originalX D.ξ (dA k v b) (dE v b)) (T.originalU D.ξ)
  (v.t + WeakNoise.variance k v b) (1+v.p) (TerminalRows.allowance v k f z i)
local notation "Rec" => PilotCharge.Record y k F U.s v i z

def measured (J : JPlan) (h : Rec) : Observation :=
  exposed d w (!j) k v b S (source y k F U.s h) J.law X
    (signed c₀ (basePilot D)) (signed c₀ (baseHigh D b))
    (covarianceOnly (s.cov J.law Z))

def pairedReading (J : JPlan) (h : Rec) :=
  reading U (twice T) u i z b h (measured D U b f i z c₀ s J h)

set_option maxHeartbeats 1450000 in
theorem facing {δ : ℝ} (hv : Valid v δ) (hq : s.q = b.q)
    (J : JPlan) (ht : z.T = D.cost b)
    (he : z.EL = v.g*(1+v.p)*TerminalRows.allowance v k f z i) :
    ∃ B : Drawn d w (!j) k v b z
        (original (twice T).disclosure.experiment k v (highAxis d w (!(!j)))) J.law s Z,
      B.B = basePilot D ∧ B.W = baseHigh D b := by
  cases j <;> exact ⟨drawn D b s hv hq J ht he,rfl,rfl⟩

set_option maxHeartbeats 1450000 in
theorem paid_path {δ τ : ℝ} (hv : Valid v δ) (hsgn : c₀^2 = 1)
    (hc : k.c = p.c) (hl : k.lam = (exp 1)⁻¹-p.c)
    (ht : s.T = u) (hq : s.q = b.q) (hd : s.d = b.d)
    (hs : ∀ l, AxisBound p (s.L l)) (hT : 0 < s.T) (hend : 1+b.ξend ≤ s.kStar p.lam)
    (hQ : s.P = fun l => (R) l+k.θ)
    (hu : 0 < τ) (hvτ : s.t = fun l => (g) l+2*τ) (hτ : mx/τ^2 ≤ p.c₀/8)
    (hB : f.B = Frames.B d w) (hn : ((F).dimV : ℝ) = z.n + f.nE)
    (hTD : i.TD = TD y d w (!j) v b U) (hG : z.G = (e).G k v (highAxis d w j))
    (hE : entranceEnergy e k v (highAxis d w j) b =
      terminalEnergy k v f z b false + terminalEnergy k v f z b true)
    (hcost : z.T = D.cost b)
    (hEL : z.EL = v.g*(1+v.p)*TerminalRows.allowance v k f z i)
    (hcov : ∀ J : JPlan, p.C * s.cov J.law Z ≤ k.C₁*(k.γ*√v.g*f.u + v.g^2*(z.eB+k.θ*f.B)))
    (he : ∀ (J : JPlan) (h : Rec), (pairedReading D U b f i z u c₀ s J h).highEnergy =
        terminalEnergy k v f z b false + terminalEnergy k v f z b true →
      Nonempty (PathWitness k v f i z b m (pairedReading D U b f i z u c₀ s J h)))
    (hr : ∀ (J : JPlan) (h : Rec), s.ResidualEstimates (μ := source y k F U.s h) (ν := J.law)
      a (lowMap y F L M) (sideMap y F L M) X (signed c₀ Z) hs (v.p+k.θ) b.H) :
    D.Joined b f z i → TerminalRows.Path U u f i z b m := by
  rintro ⟨J⟩
  apply path U (twice T) u f i z b m hv hTD
  · cases j <;> exact hG
  · cases j <;> exact hE
  intro h
  obtain ⟨B,h₁,h₂⟩ := facing D b f i z s hv hq J hcost hEL
  let B' := B.reflect c₀ hsgn
  refine ⟨entrance U (twice T) i z b h s (signed c₀ Z) B',
    receiver U (twice T) u f i z b m h s (signed c₀ Z) B' a hv hc hl ht hq hd hs hT hend hQ
      hu hvτ hτ hB hn ?_ ?_ (hr J h)⟩
  · erw [signed_cov c₀ hsgn (μ := J.law) s Z]
    exact hcov J
  unfold entrance
  rw [show B'.B = signed c₀ B.B from rfl,show B'.W = signed c₀ B.W from rfl,
    h₁,h₂]
  erw [signed_cov c₀ hsgn (μ := J.law) s Z]
  exact he J h

end Six.MeanDegrade
