import Six.MeanCovResidualKnown
import Six.MeanCovNoise
import Six.DirectSimCentered

/-! Drop the three independent increments in the original experiment. -/

noncomputable section
namespace Six.MeanCov

open MeasureTheory ProbabilityTheory Letters.Channel GaussianInputs Comparison
  FrameBridge FrameLabel PilotCharge Frames DirectSim FrameClean HeatBlocks
open scoped Classical RealInnerProductSpace

section
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {l m p : ℕ} (K : Measure (Space l)) (H : Measure (Space m)) (G : Measure (Space p))
    [IsProbabilityMeasure K] [IsProbabilityMeasure H] [IsProbabilityMeasure G]
    {Y : Ω → Space l × Space m} {U : Ω → Space p}

set_option maxHeartbeats 650000 in
theorem first_fresh (hm : Measurable Y) (hp : MemLp Y 2 μ)
    (hk : Center K id) (hh : Center H id) :
    cross (μ.prod ((K.prod H).prod G))
      (Prod.fst ∘ fun z => Y z.1 + z.2.1) (Prod.snd ∘ fun z => Y z.1 + z.2.1) =
      cross μ (Prod.fst ∘ Y) (Prod.snd ∘ Y) := by
  have hn : MeasurePreserving (fun z : (Space l × Space m) × Space p => (z.1.1,z.1.2))
      ((K.prod H).prod G) (K.prod H) := measurePreserving_fst
  exact fresh_law (μ := μ) (ν := (K.prod H).prod G)
    (X := Prod.fst ∘ Y) (Y := Prod.snd ∘ Y)
    (A := fun z => z.1.1) (B := fun z => z.1.2) hm.fst hm.snd hp.fst hp.snd hk hh hn

set_option maxHeartbeats 650000 in
theorem last_fresh (hm : Measurable Y) (hp : MemLp Y 2 μ)
    (hu : Measurable U) (hl : MemLp U 2 μ) (hg : Center G id) (hh : Center H id) :
    cross (μ.prod ((K.prod H).prod G))
      (fun z => U z.1 + z.2.2) (Prod.snd ∘ fun z => Y z.1 + z.2.1) =
      cross μ U (Prod.snd ∘ Y) := by
  have hn : MeasurePreserving (fun z : (Space l × Space m) × Space p => (z.2,z.1.2))
      ((K.prod H).prod G) (G.prod H) :=
    Measure.measurePreserving_swap.comp
      ((measurePreserving_snd (μ := K) (ν := H)).prod (MeasurePreserving.id G))
  exact fresh_law (μ := μ) (ν := (K.prod H).prod G)
    (X := U) (Y := Prod.snd ∘ Y) (A := fun z => z.2) (B := fun z => z.1.2)
    hu hm.snd hl hp.snd hg hh hn

end

variable {n : ℕ} {k : Constants} {v : Reference} {t : Scales k v}
    {P Q : Space n →ₗ[ℝ] Space n} {x : Word n}
    {d : Planes.Decomposition P Q} {w : ℝ} {j : Bool}
    (T : Table t x d w j)

local notation "e" => T.disclosure.experiment
local notation "m" => Fintype.card (parts d w (!j))
local notation "l" => Fintype.card (weak d w j)
local notation "p" => Fintype.card (TerminalRows.lowSet x d w j v)

variable (ξ : T.disclosure.experiment.Ω → Space n) (a c : ℝ) (b : Heats)
    {R : T.disclosure.experiment.Ω → unitInterval}
    (hz : MeasurePreserving (fun ω => (T.disclosure.experiment.msg ω,ξ ω,R ω))
      T.disclosure.experiment.law (x.p.dist.prod ((stdGaussian (Space n)).prod volume)))

local notation "K" => gaussian (DirectSim.basis l) (weakHeat d w j v k b)
local notation "H" => normal m b.d
local notation "G" => normal p (1-k.θ)
local notation "X" => T.originalX ξ a c
local notation "Y" => T.originalPair ξ a c
local notation "L" => lowSignal d w j x v

set_option maxHeartbeats 650000 in
include hz in
theorem original_weak :
    cross (T.originalBase b) (Prod.fst ∘ X) (Prod.snd ∘ X) =
      cross (e).law (Prod.fst ∘ Y) (Prod.snd ∘ Y) := by
  have hm := T.original_meas ξ a c hz.measurable.snd.fst
  have hp := (T.originalPair_center ξ a c hz).1
  exact first_fresh K H G hm hp (diagonal_center (weakHeat d w j v k b))
    (normal_center m b.d)

set_option maxHeartbeats 650000 in
include hz in
theorem original_low (hpilot : T.knownPilot ξ) :
    cross (T.originalBase b) (T.originalU ξ) (Prod.snd ∘ X) =
      cross (e).law (L ∘ T.pilotWord ξ) (Prod.snd ∘ Y) := by
  have hm := T.original_meas ξ a c hz.measurable.snd.fst
  have hp := (T.originalPair_center ξ a c hz).1
  have hl := T.low_lp ξ (T.ambient hz)
  have hu : Measurable (L ∘ T.pilotWord ξ) := (T.low_label ξ hpilot).mono (e).le le_rfl
  have he := last_fresh (μ := (e).law) («Y» := Y) (U := L ∘ T.pilotWord ξ)
    K H G hm hp hu hl (normal_center p (1-k.θ)) (normal_center m b.d)
  unfold Table.originalBase Table.originalX Table.originalU
  simp only [Function.comp_def] at he ⊢
  exact he

end Six.MeanCov
