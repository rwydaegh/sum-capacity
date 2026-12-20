import Six.MeanWindowHigh
import Six.MeanWindowLow
import Six.MeanDegradeReal
import Six.SyncJoinReduced
import Six.HighBand
import Six.HighCalibrate

/-! The two directional estimates apply on the same physical joining.
They leave strict margins inside the fixed band used for finite
approximation and satisfy the covariance cap in every calibration. -/

noncomputable section
namespace Six.MeanDegrade

open MeasureTheory ProbabilityTheory Letters.Channel GaussianInputs Real
  Comparison FrameBridge Frames FrameLabel FrameClean CrossWeak
  TerminalRows HeatBlocks SyncJoin FrameCov PhasePrice
open scoped ENNReal Classical RealInnerProductSpace

variable {n : ℕ} {k : Constants} {v : Reference} {t : Scales k v}
    {P Q : Space n →ₗ[ℝ] Space n} {x : Word n}
    {d : Planes.Decomposition P Q} {w : ℝ} {j : Bool}
    {T : Table t x d w j} (D : T.PilotDraw) (b : Heats)
    (s : Setup (pilotSize d w (!j)) (highSize d w (!j)))
    {B R δ E : ℝ}

local notation "m" => highSize d w (!j)
local notation "p" => pilotSize d w (!j)
local notation "X" => T.originalX D.ξ (dA k v b) (dE v b)
local notation "U" => T.originalU D.ξ
local notation "A" => weakMap d w j
local notation "L" => lowArrange d w j x v
local notation "S" => slots d w (!j)

set_option maxHeartbeats 600000 in
def physical_window
    (J : CostLow.Joined (T.originalBase b) X U (v.t + WeakNoise.variance k v b) (1+v.p) E)
    (C : Setup.Calibration B R)
    (hv : Valid v δ) (hm : max (κ k v b) (v.g*CL v.p) ≤ 1/1000)
    (ht : t.δ ≤ 1) (hb : Bounds x v.g (MeanCov.lowProj d w j))
    (hc : ∀ z, ⟪z,sigma x v.g z⟫ ≤ 8*‖z‖^2)
    (ha : ∀ i, 2 ≤ s.a i) (hq : s.q = b.q) :
    Setup.Window p m J.law (physical D b s) C.base Setup.fixedBand := by
  obtain ⟨hl,hu⟩ := max_le_iff.mp hm
  have hg : v.g ≤ 1/1000 := by
    change v.g*(1+v.p) ≤ _ at hu
    linarith only [hu,mul_pos hv.hg hv.hp]
  have hh := T.high_window D.ξ b S A L s J hv hg ht hb hc D.joint hq
  exact ⟨1/2,1/256,128,by change (1:ℝ)/2 < 3/5; norm_num,
    by change (1:ℝ)/512 < 1/256; norm_num,C.large,by change (128:ℝ) < 256; norm_num,
    T.low_window D.ξ b S A L s J hv hl hu hb D.joint ha,
    fun u => (hh u).2,fun u => (hh u).1⟩

end Six.MeanDegrade
