import Six.DirectSimMean

/-! The two readings on the original experiment have zero mean and a
finite second moment. The message and the pilot need not be independent
of the posterior mean. -/

noncomputable section
namespace Six.FrameClean.Table

open MeasureTheory ProbabilityTheory Letters.Channel GaussianInputs Comparison
  FrameBridge FrameLabel PilotCharge Frames AngleBridge AngleGeometry DirectSim HighShared HeatBlocks
open scoped ENNReal ProbabilityTheory Classical RealInnerProductSpace

variable {n : ℕ} {k : Constants} {v : Reference} {t : Scales k v}
    {P Q : Space n →ₗ[ℝ] Space n} {x : Word n}
    {d : Planes.Decomposition P Q} {w : ℝ} {j : Bool}
    (T : Table t x d w j)

local notation "F" => design d w j x v
local notation "e" => T.disclosure.experiment
local notation "m" => Fintype.card (parts d w (!j))
local notation "l" => Fintype.card (weak d w j)
local notation "p" => Fintype.card (TerminalRows.lowSet x d w j v)

variable (ξ : T.disclosure.experiment.Ω → Space n) (a c : ℝ) (b : Heats)
    {R : T.disclosure.experiment.Ω → unitInterval}
    (hz : MeasurePreserving (fun ω => (T.disclosure.experiment.msg ω,ξ ω,R ω))
      T.disclosure.experiment.law (x.p.dist.prod ((stdGaussian (Space n)).prod volume)))

include hz in
theorem pilot_center :
    Center (e).law (x.X ∘ (e).msg) ∧ Center (e).law (T.pilotWord ξ) := by
  have hp := (measurePreserving_fst (μ := x.p.dist)
    (ν := (stdGaussian (Space n)).prod (volume : Measure unitInterval))).comp hz
  have hm : MeasurePreserving (e).msg (e).law x.p.dist := hp
  have hx : Center (e).law (x.X ∘ (e).msg) := (word_center x).pull hm
  have hn := (standard_center n).pull (T.ambient hz)
  exact ⟨hx,hx.add (hn.scale (Real.sqrt k.θ))⟩

include hz in
theorem originalPair_center : Center (e).law (T.originalPair ξ a c) := by
  obtain ⟨hx,hp⟩ := T.pilot_center ξ hz
  have hm : Center (e).law T.directMean := by
    have hu : Center (e).law ((F).symbol ∘ ((F).code ∘ (e).msg)) := by
      simp only [Function.comp_def,Design.signal]
      exact hx.linear (F).part.toContinuousLinearMap
    exact hu.conditional (e).le
  have hw := ((hm.linear (restriction d w j).toContinuousLinearMap).linear
    (insertion d w (!j)).toContinuousLinearMap).scale c
  exact (hx.linear (weakSignal d w j).toContinuousLinearMap).pair
    ((hp.linear (highSignal d w j a 0).toContinuousLinearMap).add hw)

include hz in
theorem originalX_moments : Center (T.originalBase b) (T.originalX ξ a c) := by
  let L := gaussian (DirectSim.basis l) (weakHeat d w j v k b)
  let H := normal m b.d
  let U := normal p (1-k.θ)
  have hl := (diagonal_center (weakHeat d w j v k b)).pull
    (measurePreserving_fst (μ := L) (ν := H))
  have hh := (normal_center m b.d).pull (measurePreserving_snd (μ := L) (ν := H))
  have hn := (hl.pair hh).pull (measurePreserving_fst (μ := L.prod H) (ν := U))
  have hs := (T.originalPair_center ξ a c hz).pull
    (measurePreserving_fst (μ := (e).law) (ν := (L.prod H).prod U))
  exact hs.add (hn.pull (measurePreserving_snd (μ := (e).law) (ν := (L.prod H).prod U)))

include hz in
theorem originalU_moments : Center (T.originalBase b) (T.originalU ξ) := by
  let L := gaussian (DirectSim.basis l) (weakHeat d w j v k b)
  let H := normal m b.d
  let U := normal p (1-k.θ)
  have hl := (T.pilot_center ξ hz).2.linear (lowSignal d w j x v).toContinuousLinearMap
  have hu := (normal_center p (1-k.θ)).pull
    (measurePreserving_snd (μ := L.prod H) (ν := U))
  exact (hl.pull (measurePreserving_fst (μ := (e).law) (ν := (L.prod H).prod U))).add
    (hu.pull (measurePreserving_snd (μ := (e).law) (ν := (L.prod H).prod U)))

include hz in
theorem originalX_center : (∫ ω, T.originalX ξ a c ω ∂T.originalBase b) = 0 :=
  (T.originalX_moments ξ a c b hz).2

include hz in
theorem originalU_center : (∫ ω, T.originalU ξ ω ∂T.originalBase b) = 0 :=
  (T.originalU_moments ξ b hz).2

include hz in
theorem originalX_lp : MemLp (T.originalX ξ a c) 2 (T.originalBase b) :=
  (T.originalX_moments ξ a c b hz).1

include hz in
theorem originalU_lp : MemLp (T.originalU ξ) 2 (T.originalBase b) :=
  (T.originalU_moments ξ b hz).1

end Six.FrameClean.Table
