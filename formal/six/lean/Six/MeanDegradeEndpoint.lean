import Six.MeanDegradeStopTable
import Six.MeanDegradeTied
import Six.RealStopConcrete

/-! The entropy at the low end of the packed amplitude path is
the initial entropy of the physical plan, including the two
determinant shifts. -/

noncomputable section
namespace Six.MeanDegrade

open MeasureTheory ProbabilityTheory Letters.Channel GaussianInputs Real
  Comparison Comparison.TwoRows FrameBridge FrameLabel FrameClean CrossWeak
  TerminalRows SyncJoin EntranceReal EntranceReal.Stop
open scoped ENNReal Classical RealInnerProductSpace

variable {n : ℕ} {k : Constants} {v : Reference} {t : Scales k v}
    {P Q : Space n →ₗ[ℝ] Space n} {x y : Word n}
    {d : Planes.Decomposition P Q} {w : ℝ} {j : Bool}
    {T : Table t x d w j} {U : Table t y d w (!j)}
    (D : T.PilotDraw) (F : U.PilotDraw) (b : Heats)
    {f : Frame} {i z : Row} (u c₀ : ℝ)
    (s : Setup (pilotSize d w (!j)) (highSize d w (!j)))
    (J : CostLow.Joined (T.originalBase b)
      (T.originalX D.ξ (dA k v b) (dE v b)) (T.originalU D.ξ)
      (v.t + WeakNoise.variance k v b) (1+v.p) (TerminalRows.allowance v k f z i))
    (h : PilotCharge.Record y k (design d w (!j) y v) U.s v i z)

local notation "G" => design d w (!j) y v
local notation "rsQ" => frameScale y d w (!j) v k b
local notation "X" => input y k G U.s rsQ
local notation "μX" => source y k G U.s h
local notation "hx" => input_meas y k G U.s h rsQ
local notation "ix" => input_lp y k G U.s h rsQ
local notation "W" => replacement D b X c₀ y hx ix
local notation "dP" => pilotSize d w (!j)
local notation "dH" => highSize d w (!j)
local notation "A₀" => beforePair (slots d w (!j)) (r := dH) X (signed c₀ (basePilot D))
local notation "Y₀" => alongside (p := dP) X (signed c₀ (baseHigh D b))
local notation "O" => pairedReading D U b f i z u c₀ s J h

variable {ι κ E A Ξ : Type} [Fintype ι] [Fintype κ]
    [MeasurableSpace A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Ξ]
    {C : Classes ι κ E A} {δ a : ℝ}
    (hv : Valid v δ) (hg : 5*v.g ≤ b.η₀) (m : Smoothing k b)

variable (p : RealFlow.Experiment C k v f i z b (assigned d w (!j))
    (FrameLabel.direct d w (!j)) (fun _ => 1) (initialKept d w k v)
    (RealFlow.receiver F D a)
    (replacement D b (input y k (design d w (!j) y v) U.s (frameScale y d w (!j) v k b))
      c₀ y (input_meas y k (design d w (!j) y v) U.s h (frameScale y d w (!j) v k b))
      (input_lp y k (design d w (!j) y v) U.s h (frameScale y d w (!j) v k b))).packed Ξ)

include D F in
set_option maxHeartbeats 950000 in
theorem paired_stop (ha : a^2 = v.g) (hsgn : c₀^2 = 1) :
    (O).ψ₀ = (EntranceReal.Stop.normalized hv hg m y x p).φ b.ell +
      entropyShift k v f z b false + entropyShift k v f z b true := by
  obtain ⟨hb,hw,hj⟩ := stop_moments (U := U) D b c₀ J h
  have he := table_stop (U := U) D b c₀ J h hv hsgn
  exact EntranceReal.Stop.packed_stop (η := (μX).prod J.law) (V := Prod.fst ∘ A₀) (L := Prod.snd ∘ A₀)
    (Y := Y₀) F D hv hg m W p ha hb.fst hb.snd hw hj he
    (covarianceOnly (s.cov J.law (physical D b s)))

end Six.MeanDegrade
