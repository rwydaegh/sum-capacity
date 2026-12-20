import Six.MeanDegradeLive
import Six.MeanDegradeDrawn
import Six.MeanDegradeJoined
import Six.MeanDegradeWarm
import Six.DirectSimCentered
import Six.DirectSimIdentify

/-! The second input of the synchronized flow constructed on the
physical coupling. Its displacement cost is exactly the joint cost
of the plan. The two independent reference noises and the unheated
signals use the same coordinates as the pilot. -/

noncomputable section
namespace Six.MeanDegrade

open MeasureTheory ProbabilityTheory Letters.Channel GaussianInputs Real
  Comparison FrameBridge Frames FrameLabel FrameClean CrossWeak
  TerminalRows HeatBlocks SyncJoin
open scoped ENNReal Classical

variable {n : ℕ} {k : Constants} {v : Reference} {t : Scales k v}
    {P Q : Space n →ₗ[ℝ] Space n} {x : Word n}
    {d : Planes.Decomposition P Q} {w : ℝ} {j : Bool}
    {T : Table t x d w j} (D : T.PilotDraw) (b : Heats)
    (s : Setup (pilotSize d w (!j)) (highSize d w (!j)))
    {i z : Row} {f : Frame}

local notation "e" => T.disclosure.experiment
local notation "a" => dA k v b
local notation "c" => dE v b
local notation "m" => highSize d w (!j)
local notation "p" => pilotSize d w (!j)
local notation "l" => Fintype.card (lowSet x d w j v)
local notation "h" => Fintype.card (DirectSim.weak d w j)
local notation "X" => T.originalX D.ξ a c
local notation "U" => T.originalU D.ξ
local notation "A" => weakMap d w j
local notation "L" => lowArrange d w j x v
local notation "μ" => T.originalBase b
local notation "S" => slots d w (!j)
local notation "Ξ₀" => CostLow.Sample T.OriginalPoint l h
local notation "g" => noises d w (!j) k v b

def physical : Ξ₀ → Space (p+m) := second S A L v.g s X U

def basePilot (z : Ξ₀) := bare D z.1.1.1

def baseHigh : Ξ₀ → Space m := warm X

def baseNoise (T : Table t x d w j) (z : CostLow.Sample T.OriginalPoint l h) :=
  additions T z.1.1

local notation "Z" => physical D b s
local notation "N₀" => partner (Ω := T.OriginalPoint) S A L v.g
local notation "B₀" => basePilot D
local notation "W" => baseHigh D b
local notation "R" => baseNoise T

theorem physical_high (ω : Ξ₀) :
    sndMap p m (Z ω) = (√s.q)⁻¹ • W ω := encoded_high s _ _

theorem physical_low (ω : Ξ₀) :
    split S (s.displacement (Z ω) + N₀ ω) = B₀ ω + (R ω).swap := by
  change split S (s.displacement (encode s (diff S A L v.g X U ω) (W ω)) + N₀ ω) = _
  rw [displaced,diff_partner,arrange_split]
  exact bare_sum D b ω.1.1

theorem physical_product {δ : ℝ} (hv : Valid v δ)
    (J : CostLow.Joined μ X U (v.t + WeakNoise.variance k v b) (1+v.p)
      (TerminalRows.allowance v k f z i)) :
    J.law.map (fun ω => (sndMap p m (Z ω),N₀ ω)) =
      (J.law.map (sndMap p m ∘ Z)).prod (gaussian (axes p) g) := by
  have he : sndMap p m ∘ Z = fun ω => (√s.q)⁻¹ • W ω := funext (physical_high D b s)
  simp only [he,physical_high]
  exact partner_independent S A L v.g J (T.originalX_meas D.ξ a c D.measurable)
    hv.hg.le (WeakNoise.positive k v b hv).le (add_pos one_pos hv.hp).le g
    (private_noise d w (!j) k v b) (√s.q)⁻¹

end Six.MeanDegrade
