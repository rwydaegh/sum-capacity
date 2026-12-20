import Six.EntranceRealEnriched
import Six.EntranceRealLabelsPhysical
import Six.EntranceRealSharedPower

/-! The two refinements are sampled from the same original tables.
The weak signal and the tilted pilot have the same energy in the
single-sender and two-sender experiments. -/

noncomputable section
namespace Six.EntranceReal.Measured

open Letters Letters.Channel Letters.Entropy
  MeasureTheory ProbabilityTheory Comparison Comparison.TwoRows
  PilotCharge FrameLabel FrameClean FrameBridge Frames MeanDegrade SyncJoin
open scoped ENNReal ProbabilityTheory Classical

variable {n : ℕ} {k : Constants} {v : Reference} {t : Scales k v}
    {P Q : Space n →ₗ[ℝ] Space n} {x y : Word n}
    {d : Planes.Decomposition P Q} {w : ℝ} {i j : Bool}
    (T : Table t x d w i) {U : Table t y d w j}
    (D : U.PilotDraw) (a : ℝ)

local notation "F" => FrameLabel.design d w i x v
local notation "A" => T.disclosure.experiment
local notation "B" => U.disclosure.experiment
local notation "μ" => Measure.prod (AngleTerminal.Experiment.law A) (AngleTerminal.Experiment.law B)

structure Bundle where
  first : Label T
  second : Label U
  both : (original T U a).Enriched μ (first.joint second) (Label.symbol T U)
    (U.weakError ∘ Prod.snd) (rotatedLow D ∘ Prod.snd) k
  one : (interferer U).Enriched (B).law second.read (code U) U.weakError (rotatedLow D) k

set_option maxHeartbeats 550000 in
theorem bundle : Nonempty (Bundle T D a) := by
  obtain ⟨p⟩ := label_exists T
  obtain ⟨r⟩ := label_exists U
  obtain ⟨h⟩ := (original T U a).enriched μ (p.joint r) (Label.symbol T U)
    (U.weakError ∘ Prod.snd) (rotatedLow D ∘ Prod.snd) k
    (p.both r a) (U.weakError_meas.comp measurable_snd)
      ((rotatedLow_meas D).comp measurable_snd)
  obtain ⟨h'⟩ := (interferer U).enriched (B).law r.read (code U) U.weakError
    (rotatedLow D) k r.tagged U.weakError_meas (rotatedLow_meas D)
  exact ⟨⟨p,r,h,h'⟩⟩

namespace Bundle

variable {T D a} (b : Bundle T D a) {f : Frame} {z : Row}

def warm (hf : f.B = Frames.B d w)
    (hb : z.eB = U.disclosure.residualPower (highAxis d w (!j))) :
    b.one.refinement.Release (fun _ => t.r) k f z := by
  obtain ⟨hx,he⟩ := U.weak_energy
  obtain ⟨hy,hy'⟩ := rotatedLow_cost D
  exact b.one.price _ U.weakError_meas (rotatedLow_meas D) hx hy
    (he.trans hb.symm).le (by rw [hf,hb]; exact hy')

def initial (S : Fin (F).dimV → ℝ) (hf : f.B = Frames.B d w)
    (hb : z.eB = U.disclosure.residualPower (highAxis d w (!j))) :
    b.both.refinement.Release S k f z := by
  obtain ⟨hx,he⟩ := U.weak_energy
  obtain ⟨hy,hy'⟩ := rotatedLow_cost D
  have hh : MeasurePreserving Prod.snd μ (B).law := measurePreserving_snd
  refine b.both.price S (U.weakError_meas.comp measurable_snd)
    ((rotatedLow_meas D).comp measurable_snd) (hx.comp_snd _) (hy.comp_snd _) ?_ ?_
  · exact (hh.hasLaw.integral_comp hx.aestronglyMeasurable).trans_le (he.trans hb.symm).le
  · rw [hf,hb]
    exact (hh.hasLaw.integral_comp hy.aestronglyMeasurable).trans_le hy'

theorem power (ha : a^2 = v.g) (f : Frame) (r z : Row)
    (he : r.mom.e = T.disclosure.residualPower (AngleTerminal.shared d w i) - f.nE*(v.g*v.r))
    (he' : z.mom.e = U.disclosure.residualPower (AngleTerminal.shared d w j) - f.nE*(v.g*v.r))
    (hb : r.eB = T.disclosure.residualPower (highAxis d w (!i))) (l : Bool) :
    b.both.refinement.full.inputPower l = noiseExcess v r z l + length f z l * offset v l :=
  (b.both.power l).trans (Measured.power T U a ha f r z he he' hb l)

end Bundle
end Six.EntranceReal.Measured
