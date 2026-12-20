import Six.MeanCovNoise
import Six.DirectSimPilot
import Six.MeanCovResidualKnown
import Six.MeanCovResidualPosterior
import Six.HighRestore

/-! The common pilot noise has independent high and common-low
coordinates even though the same ambient draw is used for both. -/

noncomputable section
namespace Six.MeanCov

open MeasureTheory ProbabilityTheory Letters.Channel GaussianInputs Real Comparison
  FrameLabel Frames DirectSim HeatBlocks
open scoped Classical

variable {n : ℕ} (x : Word n) {P Q : Space n →ₗ[ℝ] Space n} (d : Planes.Decomposition P Q)
    (w : ℝ) (j : Bool) (v : Reference) (k : Constants)
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {I : Ω → x.I} {ξ : Ω → Space n} {a : ℝ} (c : ℝ)

local notation "m" => Fintype.card (parts d w (!j))
local notation "p" => Fintype.card (TerminalRows.lowSet x d w j v)
local notation "H" => highSignal d w j a c
local notation "K" => highSignal d w j a 0
local notation "W" => weakSignal d w j
local notation "L" => lowSignal d w j x v
local notation "N" => gaussian (DirectSim.basis m) (pilotHeat d w j k a)

def corrected (a c : ℝ) (I : Ω → x.I) (ξ : Ω → Space n) (z : Ω) :=
  highSignal d w j a c (x.X (I z)) + highSignal d w j a 0 (√k.θ • ξ z)

include v in
theorem pilot_weak (ha : 0 ≤ a)
    (hz : MeasurePreserving (fun z => (I z,ξ z)) μ (x.p.dist.prod (stdGaussian (Space n)))) :
    cross μ (fun z => W (x.X (I z))) (corrected x d w j k a c I ξ) =
      cross x.p.dist (W ∘ x.X) (H ∘ x.X) := by
  let B := fun z : Space n => K (√k.θ • z)
  have hp : MeasurePreserving B (stdGaussian (Space n)) N :=
    measurePreserving_fst.comp (pilot_noise d w j x v k ha)
  have hm := measurable_of_finite (W ∘ x.X)
  have hn := measurable_of_finite (H ∘ x.X)
  have hi := ((word_center x).linear (W).toContinuousLinearMap).1
  have hj := ((word_center x).linear (H).toContinuousLinearMap).1
  have he := fresh_right hm hi hj hp.measurable ((diagonal_center _).pull hp)
  exact (pull hz (hm.comp measurable_fst)
    ((hn.comp measurable_fst).add (hp.measurable.comp measurable_snd))).trans he

theorem pilot_common (ha : 0 ≤ a)
    (hz : MeasurePreserving (fun z => (I z,ξ z)) μ (x.p.dist.prod (stdGaussian (Space n)))) :
    cross μ (fun z => L (x.X (I z) + √k.θ • ξ z)) (corrected x d w j k a c I ξ) =
      cross x.p.dist (L ∘ x.X) (H ∘ x.X) := by
  let A := fun z : Space n => L (√k.θ • z)
  let B := fun z : Space n => K (√k.θ • z)
  have hp : MeasurePreserving (fun z => (A z,B z)) (stdGaussian (Space n))
      ((normal p k.θ).prod N) := Measure.measurePreserving_swap.comp (pilot_noise d w j x v k ha)
  have hm := measurable_of_finite (L ∘ x.X)
  have hn := measurable_of_finite (H ∘ x.X)
  have hi := ((word_center x).linear (L).toContinuousLinearMap).1
  have hj := ((word_center x).linear (H).toContinuousLinearMap).1
  have he := fresh_law hm hn hi hj (normal_center _ _) (diagonal_center _) hp
  simp only [map_add]
  exact (pull hz ((hm.comp measurable_fst).add (hp.measurable.fst.comp measurable_snd))
    ((hn.comp measurable_fst).add (hp.measurable.snd.comp measurable_snd))).trans he

end Six.MeanCov

namespace Six.MeanCov

open MeasureTheory ProbabilityTheory Letters.Channel Real Comparison FrameLabel Frames
  DirectSim FrameClean HighShared

variable {n : ℕ} {k : Constants} {v : Reference} {t : Scales k v}
    {P Q : Space n →ₗ[ℝ] Space n} {x : Word n}
    {d : Planes.Decomposition P Q} {w : ℝ} {j : Bool}
    (T : Table t x d w j) (ξ : T.disclosure.experiment.Ω → Space n) (a c : ℝ)
    {R : T.disclosure.experiment.Ω → unitInterval}

local notation "e" => T.disclosure.experiment
local notation "D" => (fun ω => warmNoise d w j 1 (Table.directResidual T ω))

private theorem add_difference {h q : ℕ} (L : Space q →ₗ[ℝ] Space h) (s : ℝ)
    (x y : Space q) (a b : Space h) :
    a + b + s • L y = a + s • L x + b - s • L (x-y) := by
  rw [map_sub,smul_sub]
  abel

set_option maxHeartbeats 650000 in
theorem difference :
    Prod.snd ∘ T.originalPair ξ a c =
      fun ω => corrected x d w j k a c (e).msg ξ ω - c • D ω := by
  funext ω
  simp only [Function.comp_apply,Table.originalPair,Table.pilotWord,corrected,warmNoise,
    HighShared.single d w j x v a c,map_add,one_smul]
  exact add_difference ((insertion d w (!j)).comp (restriction d w j)) c
    ((design d w j x v).part (x.X ((e).msg ω))) (T.directMean ω)
    (highSignal d w j a 0 (x.X ((e).msg ω))) (highSignal d w j a 0 (√k.θ • ξ ω))

theorem corrected_lp (hz : MeasurePreserving ξ (e).law (stdGaussian (Space n))) :
    MemLp (corrected x d w j k a c (e).msg ξ) 2 (e).law := by
  have hn : MemLp ξ 2 (e).law := IsGaussian.memLp_two_id.comp_measurePreserving hz
  have h₁ := T.message_lp.continuousLinearMap_comp
    (highSignal d w j a c).toContinuousLinearMap
  have h₂ := (hn.const_smul (√k.θ)).continuousLinearMap_comp
    (highSignal d w j a 0).toContinuousLinearMap
  exact h₁.add h₂

theorem residual_lp : MemLp D 2 (e).law := by
  have h := (T.residual_lp.continuousLinearMap_comp (restriction d w j).toContinuousLinearMap)
    |>.continuousLinearMap_comp (insertion d w (!j)).toContinuousLinearMap
  exact h.const_smul (1:ℝ)

theorem message_noise
    (hz : MeasurePreserving (fun ω => ((e).msg ω,ξ ω,R ω))
      (e).law (x.p.dist.prod ((stdGaussian (Space n)).prod volume))) :
    MeasurePreserving (fun z => ((e).msg z,ξ z)) (e).law
      (x.p.dist.prod (stdGaussian (Space n))) :=
  ((MeasurePreserving.id x.p.dist).prod (measurePreserving_fst
    (μ := stdGaussian (Space n)) (ν := (volume : Measure unitInterval)))).comp hz

end Six.MeanCov
