import Six.MeanDegradeUnscale
import Six.MeanDegradeSign
import Six.MeanDegradeStopAxes
import Six.RealStopFlow
import Six.RealStopSlots
import Six.RealFlowInput

/-! A concrete trial input for the amplitude path. The sender's two
pilot components keep the same amplitude. The high components vary
on the private and common axes of the chosen frame. -/

noncomputable section
namespace Six.MeanDegrade

open MeasureTheory ProbabilityTheory Letters.Channel GaussianInputs Real
  Comparison Comparison.TwoRows FrameBridge Frames FrameLabel FrameClean CrossWeak
  TerminalRows HeatBlocks EntranceReal EntranceReal.Stop
open scoped ENNReal Classical

section Heat
variable {n : ℕ} {P Q : Space n →ₗ[ℝ] Space n} (d : Planes.Decomposition P Q)
    (w : ℝ) (i : Bool) (k : Constants) (v : Reference) (b : Heats)

def kept (t : d.Index) := if Frames.tag d w t = (false,false) then v.g*(1-k.θ) else v.g

local notation "S" => RealFlow.extend (assigned d w i) (kept d w k v) (fun _ => 2*b.d)

theorem kept_pos {δ : ℝ} (hv : Valid v δ) (hf : k.θ < 1) (t : d.Index) :
    0 < kept d w k v t := by
  unfold kept
  split
  · exact mul_pos hv.hg (sub_pos.mpr hf)
  · exact hv.hg

theorem private_end (l : Fin (count d w i)) :
    S (pilotSlot d w i l).val = v.g := by
  rw [RealFlow.extend,private_none]
  simp only [kept,pilot_tag]
  cases i <;> simp

theorem common_end (l : Fin (lowSize d w)) :
    S (commonSlot d w i l).val = v.g*(1-k.θ) := by
  rw [RealFlow.extend,common_none]
  simp only [kept,common_tag,ite_true]

theorem active_end (t : d.Index) (h : t ∈ parts d w i) : S t = 2*b.d := by
  have hh := (Finset.mem_filter.mp h).2
  have hu : (EntranceReal.Stop.tags d w i t).2 = true := by cases i <;> exact hh
  simp only [RealFlow.extend,assigned,hu,ite_true]

end Heat

variable {n : ℕ} {k : Constants} {v : Reference} {t : Scales k v}
    {P Q : Space n →ₗ[ℝ] Space n} {x : Word n}
    {d : Planes.Decomposition P Q} {w : ℝ} {j : Bool}
    {T : Table t x d w j} (D : T.PilotDraw) (b : Heats)
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (F : Ω → Space (pilotSize d w (!j) + highSize d w (!j)))
    (c₀ : ℝ) (hf : Measurable F) (hi : MemLp F 2 μ) (y : Word n)
    {i z : Row} {f : Frame}

local notation "σ" => EntranceReal.Stop.axes d w (!j) y v
local notation "ha" => stop_add d w (!j) y v
local notation "hc" => stop_smul d w (!j) y v
local notation "row" => assigned d w (!j)
local notation "E" => FrameLabel.direct d w (!j)
local notation "H" => factors row k v b
local notation "V" => RealFlow.extend row (fun _ => 1) (amp k v b b.ell)
local notation "e" => T.disclosure.experiment
local notation "m" => highSize d w (!j)
local notation "dimP" => pilotSize d w (!j)
set_option maxHeartbeats 600000 in
def replacement (hf : Measurable F) (hi : MemLp F 2 μ) :
    RealFlow.Input (Space n) (μ.prod (e).law) where
  X := stationary (T := T) F σ ha hc H
  Q := signed c₀ (mobile D b σ ha hc H V)
  mx := stationary_meas (T := T) F σ ha hc H hf
  mq := (mobile_meas (Ω := Ω) D b σ ha hc H V).const_smul c₀
  ix := stationary_lp (T := T) F σ ha hc H hi
  iq := (mobile_lp (μ := μ) D b σ ha hc H V).const_smul c₀

end Six.MeanDegrade
