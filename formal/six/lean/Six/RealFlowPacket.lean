import Six.RealFlowBare
import Six.RealFlowDirect
import Six.EntranceRealShift
import Six.MeanDegradeFlow

/-! A common formula for the retained observation and the high
translation, on the two equivalent sender laws. -/

noncomputable section
namespace Six.EntranceReal.RealFlow

open MeasureTheory ProbabilityTheory Letters.Channel GaussianInputs Real
  Comparison Comparison.TwoRows FrameLabel FrameClean MeanDegrade SyncJoin
open scoped Classical RealInnerProductSpace

section Formula

variable {n : ℕ} {P Q : Space n →ₗ[ℝ] Space n} (d : Planes.Decomposition P Q)
    (w : ℝ) (i : Bool) (x : Word n) (k : Constants) (v : Reference) (b : Heats)
    (s u : ℝ)

local notation "E" => FrameLabel.direct d w i
local notation "G" => design d w i x v
local notation "σ" => Stop.axes d w i x v
local notation "R" => Stop.assigned d w i
local notation "β" => extend R (fun _ => 1) (amp k v b u)
local notation "p" => pilotSize d w i
local notation "m" => highSize d w i
local notation "α" => MeanDegrade.count d w i
local notation "l" => lowSize d w

abbrev Packet := ((Space p × Space m) × ((Space α × Space l) × Space m)) × Space n

def packet (z : Packet d w i) :=
  let f := (s * √v.g) • insertHigh d w i z.1.2.2
  ((σ).symm
    (MeanDegrade.split (slots d w i) z.1.1.1 +
      (s • z.1.2.1 + (√v.g • (σ z.2).1.1,√(v.g*(1-k.θ)) • (σ z.2).1.2)),
    z.1.1.2 + FrameLabel.project E (parts d w i) (FineRotation.diag E β f)), f)

set_option maxHeartbeats 850000 in
theorem packet_meas : Measurable (packet d w i x k v b s u) := by
  let f (z : Packet d w i) := (s * √v.g) • insertHigh d w i z.1.2.2
  have hf : Measurable f := ((insertHigh d w i).continuous.measurable.comp
    measurable_fst.snd.snd).const_smul (s * √v.g)
  have hn : Measurable (fun z : Packet d w i =>
      (√v.g • (σ z.2).1.1,√(v.g*(1-k.θ)) • (σ z.2).1.2)) :=
    ((((σ).measurable.comp measurable_snd).fst.fst).const_smul (√v.g)).prodMk
      ((((σ).measurable.comp measurable_snd).fst.snd).const_smul (√(v.g*(1-k.θ))))
  have hh : Measurable (fun z : Packet d w i => z.1.1.2 + FrameLabel.project E (parts d w i) (FineRotation.diag E β (f z))) :=
    measurable_fst.fst.snd.add ((FrameLabel.project E (parts d w i)).continuous_of_finiteDimensional.measurable.comp
      ((FineRotation.diag E β).continuous.measurable.comp hf))
  exact ((σ).symm.measurable.comp
    ((((MeanDegrade.split (slots d w i)).measurable.comp measurable_fst.fst.fst).add
      ((measurable_fst.snd.fst.const_smul s).add hn)).prodMk hh)).prodMk hf

end Formula

variable {n : ℕ} {k : Constants} {v : Reference} {t : Scales k v}
    {P Q : Space n →ₗ[ℝ] Space n} {x y : Word n}
    {d : Planes.Decomposition P Q} {w : ℝ} {j : Bool}
    {T : Table t x d w (!j)} {U : Table t y d w j}
    (D : T.PilotDraw) (F : U.PilotDraw) (b : Heats) (s u : ℝ)
    {i z : Row} (h : PilotCharge.Record x k (design d w (!j) x v) T.s v i z)

local notation "A" => T.disclosure.experiment
local notation "B" => U.disclosure.experiment
local notation "I" => Frames.active d w (!j)
local notation "q" => Fintype.card (↥(I) ⊕ Fin 0)
local notation "μ" => Measure.prod (Measure.prod T.disclosure.experiment.law U.disclosure.experiment.law)
  (normal q k.θ)
local notation "γ" => stdGaussian (Space n)
local notation "G" => design d w (!j) x v
local notation "ρ" => source x k G T.s h
local notation "a" => s * √v.g
local notation "P₀" => packet d w (!j) x k v b s u

set_option maxHeartbeats 1500000 in
theorem packet_law (hD : D.Matched) :
    ((μ).prod γ).map (fun r => (Measured.shift D F a b u r,movingWord T F a r.1)) =
    (((ρ).prod (B).law).prod γ).map (fun r =>
      P₀ ((staticSignal T r.1.1,originalPair F r.1.2),r.2)) := by
  let W := ((A).Ω × (B).Ω) × Space q
  let f (z : W × Space n) : Packet d w (!j) :=
    ((ownSignal D z.1.1.1,freshPair F (z.1.1.2,z.1.2)),z.2)
  let g (z : (Source x G × (B).Ω) × Space n) : Packet d w (!j) :=
    ((staticSignal T z.1.1,originalPair F z.1.2),z.2)
  let M : Measure (Packet d w (!j)) := (((ρ).map (staticSignal T)).prod ((B).law.map (originalPair F))).prod γ
  have hp : MeasurePreserving f ((μ).prod γ) M :=
    (((ownSignal_law D h hD).prod (freshPair_law F)).comp
      (measurePreserving_prodAssoc _ _ _)).prod (MeasurePreserving.id _)
  have hq : MeasurePreserving g (((ρ).prod (B).law).prod γ) M :=
    ((show MeasurePreserving (staticSignal T) ρ ((ρ).map (staticSignal T)) from
      ⟨staticSignal_meas h,rfl⟩).prod
      (show MeasurePreserving (originalPair F) (B).law ((B).law.map (originalPair F)) from
        ⟨originalPair_meas F,rfl⟩)).prod (MeasurePreserving.id _)
  have he : (fun r : W × Space n => (Measured.shift D F a b u r,movingWord T F a r.1)) =
      (P₀) ∘ f := by
    funext r
    change _ = P₀ (f r)
    simp only [Measured.shift,Measured.shiftData,packet,f,ownSignal,
      freshPair,bare,Prod.smul_mk,Prod.mk_add_mk,smul_smul,movingWord]
    rfl
  change ((μ).prod γ).map _ = (((ρ).prod (B).law).prod γ).map ((P₀) ∘ g)
  have hm := packet_meas d w (!j) x k v b s u
  rw [he]
  have hu : MeasurePreserving (P₀) M (M.map (P₀)) := ⟨hm,rfl⟩
  exact (hu.comp hp).map_eq.trans (hu.comp hq).map_eq.symm

end Six.EntranceReal.RealFlow
