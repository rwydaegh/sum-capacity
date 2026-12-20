import Six.MeanDegradeTied
import Six.MeanWindowHighJoin

/-! The two estimates required for a receiver on its actual trial
law. The covariance window is derived before the finite estimates
are applied. A change of notation for the calibration accuracy is
just transport along an equality of real numbers. -/

noncomputable section
namespace Six.MeanDegrade

open MeasureTheory ProbabilityTheory Letters.Channel Real
  Comparison Comparison.TwoRows FrameBridge FrameLabel FrameClean CrossWeak
  TerminalRows SyncJoin SyncComplement
open scoped ENNReal Classical RealInnerProductSpace

section Accuracy

variable {n m j l : ℕ} (s : Setup n m) {b : Base} {p : Margin b}
    {ε η : ℝ} (a : Accuracy p ε) (h : ε = η)
    (A : Space (n+m) →L[ℝ] Space l) (B : Space (n+m) →L[ℝ] Space j)
    {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ : Measure Ω} {ν : Measure Ξ}
    (X : Ω → Space (n+m)) (Z : Ξ → Space (n+m))
    (hs : ∀ i, AxisBound p (s.L i)) (P t : ℝ)

def adjust (h : ε = η) : Accuracy p η := h ▸ a

theorem adjust_estimates
    (hr : s.ResidualEstimates (μ := μ) (ν := ν) a A B X Z hs P t) :
    s.ResidualEstimates (μ := μ) (ν := ν) (adjust a h) A B X Z hs P t := by
  subst η
  exact hr

end Accuracy

variable {n : ℕ} {k : Constants} {v : Reference} {t : Scales k v}
    {P Q : Space n →ₗ[ℝ] Space n} {x y : Word n}
    {d : Planes.Decomposition P Q} {w : ℝ} {j : Bool}
    {T : Table t x d w j} (D : T.PilotDraw) (U : Table t y d w (!j))
    (b : Heats) (f : Frame) (i z : Row) (u : ℝ) (m : Smoothing k b)
    (c₀ : ℝ) (s : Setup (pilotSize d w (!j)) (highSize d w (!j)))
    {B R : ℝ} (C : Setup.Calibration B R)
    (hs : ∀ l, AxisBound C.margin (s.L l))

local notation "F" => design d w (!j) y v
local notation "r" => frameScale y d w (!j) v k b
local notation "Z" => signed c₀ (physical D b s)
local notation "X" => input y k F U.s r
local notation "L" => lowSet y d w (!j) v
local notation "M" => selected y d w (!j) v
local notation "JPlan" => CostLow.Joined (T.originalBase b)
  (T.originalX D.ξ (dA k v b) (dE v b)) (T.originalU D.ξ)
  (v.t + WeakNoise.variance k v b) (1+v.p) (TerminalRows.allowance v k f z i)
local notation "Rec" => PilotCharge.Record y k F U.s v i z

def EulerReady : Prop :=
  ∀ (J : JPlan) (h : Rec), (pairedReading D U b f i z u c₀ s J h).highEnergy =
        terminalEnergy k v f z b false + terminalEnergy k v f z b true →
      Nonempty (PathWitness k v f i z b m (pairedReading D U b f i z u c₀ s J h))

def SyncReady : Prop :=
  ∀ (J : JPlan) (h : Rec), Setup.Window (pilotSize d w (!j)) (highSize d w (!j))
      J.law Z C.base Setup.fixedBand →
    s.ResidualEstimates (μ := source y k F U.s h) (ν := J.law)
      C.accuracy (lowMap y F L M) (sideMap y F L M) X Z hs (v.p+k.θ) b.H

set_option maxHeartbeats 850000 in
theorem window_estimates {δ : ℝ} (hv : Valid v δ) (hsgn : c₀^2 = 1)
    (hm : max (κ k v b) (v.g*PhasePrice.CL v.p) ≤ 1/1000)
    (ht : t.δ ≤ 1) (hb : FrameCov.Bounds x v.g (MeanCov.lowProj d w j))
    (hc : ∀ w, ⟪w,FrameCov.sigma x v.g w⟫ ≤ 8*‖w‖^2)
    (ha : ∀ i, 2 ≤ s.a i) (hq : s.q = b.q)
    (hε : C.ε = k.ε) (hr : SyncReady D U b f i z c₀ s C hs)
    (J : JPlan) (h : Rec) :
    s.ResidualEstimates (μ := source y k F U.s h) (ν := J.law)
      (adjust C.accuracy hε) (lowMap y F L M) (sideMap y F L M) X Z hs (v.p+k.θ) b.H := by
  have hw := physical_window D b s J C hv hm ht hb hc ha hq
  exact adjust_estimates s C.accuracy hε _ _ _ _ hs _ _ (hr J h (signed_window c₀ hsgn hw))

end Six.MeanDegrade
