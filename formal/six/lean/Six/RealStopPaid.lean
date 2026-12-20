import Six.RealStopReceiver
import Six.MeanDegradeEndpoint

/-! Supply the entrance hypothesis of the synchronized comparison for
every admissible joining of the opposite sender. The amplitude path
uses the receiver record and is independent of the joining. -/

noncomputable section
namespace Six.EntranceReal.Stop

open MeasureTheory ProbabilityTheory Letters.Channel GaussianInputs Real
  Comparison Comparison.TwoRows FrameLabel FrameClean FrameBridge
  Classes Measured MeanDegrade SyncJoin TerminalRows CrossWeak Set
open scoped Classical RealInnerProductSpace

variable {n : ℕ} {k : Constants} {v : Reference} {t : Scales k v}
    {P Q : Space n →ₗ[ℝ] Space n} {x y : Word n}
    {d : Planes.Decomposition P Q} {w : ℝ} {j : Bool}
    {T : Table t x d w (!j)} {U : Table t y d w j}
    (D : T.PilotDraw) (F : U.PilotDraw)
    {f : Frame} {i z : Row} {b : Heats} {δ a : ℝ}
    (u c₀ : ℝ) (s : Setup (pilotSize d w (!j)) (highSize d w (!j)))
    {A B Ξ : Type} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace Ξ]
    (r : Refinement (Measured.original T U a) A) (l : Refinement (interferer U) B)
    (hv : Valid v δ) (hg : 5*v.g ≤ b.η₀) (m : Smoothing k b)

local notation "G" => FrameLabel.design d w (!j) x v
local notation "Rec" => PilotCharge.Record x k G T.s v i z
local notation "rsQ" => frameScale x d w (!j) v k b
local notation "X" => MeanDegrade.input x k G T.s rsQ
local notation "JPlan" => CostLow.Joined (U.originalBase b)
  (U.originalX F.ξ (dA k v b) (dE v b)) (U.originalU F.ξ)
  (v.t + WeakNoise.variance k v b) (1+v.p) (TerminalRows.allowance v k f z i)
local notation "row" => assigned d w (!j)
local notation "e" => FrameLabel.direct d w (!j)
local notation "C" => Measured.original T U a
local notation "H" => initialKept d w k v

local notation "R" => RealFlow.receiver D F a

include hv hg in
set_option maxHeartbeats 2400000 in
theorem paid_endpoint (ha : a^2 = v.g) (hsgn : c₀^2 = 1)
    (hr : 8*t.r ≤ b.η₀) (hl : 1 ≤ m.late) (hδ : t.δ ≤ 1)
    (hsmall : 64*3*v.g ≤ t.δ*t.r) (hw : 32*3/t.r ≤ t.W)
    (hw' : t.W ≤ m.warm) (hk : t.W*t.δ ≤ k.res)
    (hE : i.Dstar = T.star U a) (hB : i.eB = T.disclosure.residualPower (highAxis d w j))
    (hwarm : U.dev t.r ≤ t.W * Comparison.residual v z i)
    (h₁ : r.Release ((C).S k v b 1) k f z)
    (h₂ : l.Release (fun _ => t.r) k f z)
    (h₃ : ∀ w' ∈ Icc b.ell (1-b.η₀), r.Visible ((C).S k v b w') l.full
      (variance k v b w' true / v.g))
    (hstart : StartBound x y d w (!j) k v a f i z)
    (hp : ∀ h : Rec, Nonempty (RealFlow.Experiment r.full k v f i z b row e (fun _ => 1) H R
      (replacement F b X c₀ x (input_meas x k G T.s h rsQ) (input_lp x k G T.s h rsQ)).packed Ξ)) :
    ∀ (J : JPlan) (h : Rec), (pairedReading F T b f i z u c₀ s J h).highEnergy =
        terminalEnergy k v f z b false + terminalEnergy k v f z b true →
      Nonempty (PathWitness k v f i z b m (pairedReading F T b f i z u c₀ s J h)) := by
  intro J h he
  obtain ⟨p⟩ := hp h
  let W := replacement F b X c₀ x (input_meas x k G T.s h rsQ) (input_lp x k G T.s h rsQ)
  exact Stop.receiver D F r l hv hg m W p (pairedReading F T b f i z u c₀ s J h) ha
    hr hl hδ hsmall hw hw' hk hE hB hwarm h₁ h₂ h₃ hstart
    (paired_stop F D b u c₀ s J h hv hg m p ha hsgn) he

end Six.EntranceReal.Stop
