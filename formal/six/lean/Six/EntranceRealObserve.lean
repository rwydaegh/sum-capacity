import Six.EntranceRealShift
import Six.EntranceRealLabelsPhysical
import Six.HighJoint
import Six.SyncJoinRotate
import Six.SyncJoinScore

/-! Recovering the shift from the two original labels and the two
additional readings. No information about the active Gaussian noise
is needed. -/

noncomputable section
namespace Six.EntranceReal.Measured

open MeasureTheory ProbabilityTheory Letters.Channel GaussianInputs Real
  Comparison Comparison.TwoRows FrameLabel FrameClean MeanDegrade DirectSim RealFlow
  PilotCharge SyncJoin
open scoped Classical RealInnerProductSpace

variable {n : ℕ} {k : Constants} {v : Reference} {t : Scales k v}
    {P Q : Space n →ₗ[ℝ] Space n} {x y : Word n}
    {d : Planes.Decomposition P Q} {w : ℝ} {j : Bool}
    {T : Table t x d w (!j)} {U : Table t y d w j}
    (p : Label T) (r : Label U)
    (D : T.PilotDraw) (F : U.PilotDraw) (s a : ℝ) (b : Heats) (u : ℝ)

local notation "A" => T.disclosure.experiment
local notation "B" => U.disclosure.experiment
local notation "I" => Frames.active d w (!j)
local notation "q" => Fintype.card (↥(I) ⊕ Fin 0)
local notation "l" => Fintype.card (bothLow d w)
local notation "W" => (T.disclosure.experiment.Ω × U.disclosure.experiment.Ω) × Space q
local notation "E" => FrameLabel.direct d w (!j)
local notation "G" => design d w (!j) x v
local notation "σ" => Stop.axes d w (!j) x v
local notation "R" => Stop.assigned d w (!j)
local notation "β" => extend R (fun _ => 1) (amp k v b u)

def seen (z : W × Space n) :=
  HighExtras.tag (p.joint r) (U.weakError ∘ Prod.snd) (rotatedLow F ∘ Prod.snd)
    (z.1,extraNoise d w j x v s z.2)

abbrev known : MeasurableSpace (W × Space n) := MeasurableSpace.comap (seen p r F s) inferInstance

local notation "m" => known p r F s

theorem seen_meas : Measurable[m] (seen p r F s) := comap_measurable _

theorem first_known : @Measurable _ _ m (A).labels (fun z : W × Space n => z.1.1.1) := by
  rw [p.known,measurable_comap_iff]
  have h := (seen_meas p r F s).fst.fst
  exact h.fst.fst.prodMk h.snd.fst

variable (T U) in
def testPoint (z : W × Space n) : U.TestPoint :=
  (((z.1.1.2,0),z.1.2),s • fillNoise d w j (σ z.2).1.1)

theorem second_known : @Measurable _ _ m (U.retained r.read F.ξ) (testPoint T U s) := by
  rw [FrameClean.Table.retained,measurable_comap_iff]
  have h := seen_meas p r F s
  have hc := h.fst.fst
  have hl := hc.fst.snd.prodMk hc.snd.snd
  have ht := (fstMap q l).continuous.measurable.comp h.snd
  simp only [Function.comp_def,seen,HighExtras.tag,rotatedLow,extraNoise,map_add,fst_stack] at ht
  exact (hl.prodMk h.fst.snd).prodMk ht

theorem common_known : Measurable[m] (fun z : W × Space n => (σ z.2).1.2) := by
  have h := (sndMap q l).continuous.measurable.comp (seen_meas p r F s).snd
  simp only [Function.comp_def,seen,HighExtras.tag,rotatedLow,extraNoise,map_add,snd_stack,zero_add] at h
  exact h

theorem moving_known : Measurable[m] (fun z : W × Space n => movingWord T F a z.1) := by
  have h := ((U.base_known F.ξ 1 1 r.read r.known F.known).snd.comp (second_known p r F s))
  exact ((insertHigh d w (!j)).continuous.measurable.comp h).const_smul a

theorem pilot_low_known :
    Measurable[m] (fun z : W × Space n => lowSignal d w j y v (U.pilotWord F.ξ z.1.1.2)) := by
  have h := (U.low_known r.read F.ξ r.known F.known).comp (second_known p r F s)
  simp only [Function.comp_def,FrameClean.Table.fullPilot,map_add,replace_low,testPoint] at h
  simp only [FrameClean.Table.pilotWord,map_add]
  exact h

theorem pilot_weak_known (ha : a = s * √v.g) (hs : s^2 = 1) :
    Measurable[m] (fun z : W × Space n =>
      a • weakMap d w j (weakSignal d w j (y.X ((B).msg z.1.1.2))) + √v.g • (σ z.2).1.1) := by
  have h := (U.weak_known r.read F.ξ r.known F.known).comp (second_known p r F s)
  have he (z : W × Space n) :
      a • weakMap d w j (U.weakReading (testPoint T U s z)) =
        a • weakMap d w j (weakSignal d w j (y.X ((B).msg z.1.1.2))) + √v.g • (σ z.2).1.1 := by
    have hu (z : Space q) : unpack d w j (s • z) = s • unpack d w j z := by ext; rfl
    have hh : a * s = √v.g := by rw [ha,mul_comm _ s,← mul_assoc,← sq,hs,one_mul]
    rw [FrameClean.Table.weakReading,map_add,smul_add]
    change _ + a • weakMap d w j (unpack d w j (s • fillNoise d w j (σ z.2).1.1)) = _
    rw [hu,map_smul,fillNoise_eq,smul_smul,hh]
    rfl
  simp_rw [← he]
  exact ((weakMap d w j).continuous.measurable.comp h).const_smul a

set_option maxHeartbeats 550000 in
theorem shift_known (ha : a = s * √v.g) (hs : s^2 = 1) :
    Measurable[m] (shift D F a b u) := by
  have h₀ := first_known p r F s
  have h₁ := (MeanDegrade.split (MeanDegrade.slots d w (!j))).measurable.comp
    (Measurable.comp D.known h₀)
  have h₂ := pilot_weak_known p r F s a ha hs
  have h₃ := (((lowArrange d w j y v).continuous.measurable.comp
    (pilot_low_known p r F s)).const_smul a).add
      ((common_known p r F s).const_smul (√(v.g*(1-k.θ))))
  have h₄ := (T.direct_known.comp h₀).add
    ((G).part.continuous_of_finiteDimensional.measurable.comp
      ((FineRotation.diag E β).continuous.measurable.comp (moving_known p r F s a)))
  exact (σ).symm.measurable.comp ((h₁.add (h₂.prodMk h₃)).prodMk h₄)

end Six.EntranceReal.Measured
