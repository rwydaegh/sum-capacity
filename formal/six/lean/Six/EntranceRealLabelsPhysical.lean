import Six.EntranceRealGather
import Six.EntranceRealInterferer
import Six.HighWitness
import Six.MeanDegradeLow

/-! The selected labels on the original draws, and the two extra
readings of the interfering word. The last reading includes independent
standard noise for the kept low coordinates. Its signal there is zero. -/

noncomputable section
namespace Six.EntranceReal.Measured

open Letters Letters.Channel Letters.Entropy
  MeasureTheory ProbabilityTheory Comparison PilotCharge FrameLabel FrameClean FrameBridge
  Frames MeanDegrade SyncJoin
open scoped ENNReal ProbabilityTheory Classical

variable {n : ℕ} {k : Constants} {v : Reference} {t : Scales k v}
    {P Q : Space n →ₗ[ℝ] Space n} {x y : Word n}
    {d : Planes.Decomposition P Q} {w : ℝ} {i j : Bool}
    (T : Table t x d w i) (U : Table t y d w j)

local notation "F" => FrameLabel.design d w i x v
local notation "G" => FrameLabel.design d w j y v
local notation "S" => FrameCleanRef.shared d w i
local notation "A" => T.disclosure.experiment
local notation "B" => U.disclosure.experiment
local notation "I" => Frames.active d w (!j)
local notation "q" => Fintype.card (↥(I) ⊕ Fin 0)
local notation "l" => Fintype.card (bothLow d w)

def code (z : (A).Ω) := (F).code ((A).msg z)

theorem code_meas : Measurable (code T) := (measurable_of_finite (F).code).comp (A).msg_meas

structure Label where
  read : (A).Ω → Tag x F
  measurable : Measurable read
  known : (A).labels = MeasurableSpace.comap read inferInstance
  law : MeasurePreserving (fun z => (read z,code T z)) (A).law
    (Pilots.single x k F T.s T.hw T.hp)

theorem label_exists : Nonempty (Label T) := by
  obtain ⟨L,hl,hk,he⟩ := T.coupled
  exact ⟨⟨L,hl,hk,hl.prodMk (code_meas T),he⟩⟩

namespace Label

variable {T U} (p : Label T) (r : Label U)

theorem tagged : (interferer T).Tagged (A).law p.read (code T) := p.law

def joint (z : (A).Ω × (B).Ω) := Pilots.gather x y F G (p.read z.1,r.read z.2)
def symbol (T : Table t x d w i) (U : Table t y d w j) := Prod.map (code T) (code U)

set_option maxHeartbeats 550000 in
theorem both (a : ℝ) :
    (original T U a).Tagged ((A).law.prod (B).law) (p.joint r) (symbol T U) :=
  (Pilots.gather_symbols x y k F G T.s U.s T.hw U.hw T.hp U.hp S
    (Pair.signal (F).symbol (padded x y d w i j v) a)).comp (p.law.prod r.law)

set_option maxHeartbeats 650000 in
theorem mean : T.directMean =ᵐ[(A).law] tagMean x k F T.s ∘ p.read := by
  let : Nonempty (Fin (F).count) := Nonempty.map (code T) (nonempty_of_isProbabilityMeasure (A).law)
  have hc := code_meas T
  have hs := p.measurable
  have he := p.law.map_eq
  have hf := congrArg Measure.fst he
  rw [Measure.fst_map_prodMk hs hc,Pilots.single,Measure.fst_compProd] at hf
  have hd := condDistrib_ae_eq_of_measure_eq_compProd_of_measurable hs hc
    (κ := PilotSeed.postKernel T.s T.hp) (μ := (A).law) (by rw [he,hf]; rfl)
  have hi : Integrable ((F).symbol ∘ code T) (A).law := Integrable.of_finite.comp_measurable hc
  have hm := condExp_ae_eq_integral_condDistrib hs hc.aemeasurable
    (measurable_of_finite (F).symbol).stronglyMeasurable hi
  unfold FrameClean.Table.directMean
  rw [p.known]
  filter_upwards [hm,ae_of_ae_map hs.aemeasurable hd] with z hz hk
  erw [hz,hk]
  exact Law.integral_dist _ _

theorem centered :
    ∀ᵐ z ∂(A).law, ShiftLaw.center ((T.s (p.read z).1).post (p.read z).2)
      (F).symbol (code T z) = (F).part (x.X ((A).msg z)) - T.directMean z := by
  filter_upwards [p.mean] with z hz
  rw [hz,ShiftLaw.center,code,Design.signal]
  rfl

end Label

variable {U} (D : U.PilotDraw)

def rotatedLow (z : (B).Ω) := stack (U.rotated D.ξ z) (0 : Space l)

theorem rotatedLow_meas : Measurable (rotatedLow D) :=
  (pack q l).measurable.comp ((U.rotated_meas D.measurable).prodMk measurable_const)

theorem rotatedLow_cost :
    Integrable (fun z => ‖rotatedLow D z‖^2) (B).law ∧
    (∫ z, ‖rotatedLow D z‖^2 ∂(B).law) ≤
      2*k.θ*Frames.B d w + 2*U.disclosure.residualPower (highAxis d w (!j)) := by
  have he : MeasurePreserving D.ξ (B).law (stdGaussian (Space n)) :=
    measurePreserving_fst.comp (measurePreserving_snd.comp D.joint)
  simpa only [rotatedLow,stack_sq,norm_zero,zero_pow (by decide : 2 ≠ 0),add_zero] using
    U.rotated_cost he

end Six.EntranceReal.Measured
