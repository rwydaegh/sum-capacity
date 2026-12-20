import Six.HighWitness
import Six.DirectSimCentered

/-! The refreshed private pilot and the posterior mean in the common
row. The extra pilot noise is independent of the two sender draws. -/

noncomputable section
namespace Six.EntranceReal.RealFlow

open MeasureTheory ProbabilityTheory Letters.Channel GaussianInputs Comparison
  FrameBridge FrameLabel PilotCharge Frames AngleBridge AngleGeometry DirectSim HighShared Real
  FrameClean Finset
open scoped ENNReal ProbabilityTheory Classical RealInnerProductSpace

variable {n : ℕ} {k : Constants} {v : Reference} {t : Scales k v}
    {P Q : Space n →ₗ[ℝ] Space n} {x y : Word n}
    {d : Planes.Decomposition P Q} {w : ℝ} {j : Bool}
    (T : Table t x d w (!j)) {U : Table t y d w j} (F : U.PilotDraw)

local notation "G" => design d w j y v
local notation "e" => U.disclosure.experiment
local notation "I" => Frames.active d w (!j)
local notation "q" => Fintype.card (↥(I) ⊕ Fin 0)
local notation "N" => normal q k.θ

def freshHigh (r : (e).Ω × Space q) :=
  highSignal d w j 1 0 (y.X ((e).msg r.1) +
    DirectSim.replace d w j k.θ (F.ξ r.1) r.2) + warmNoise d w j 1 (U.directMean r.1)

def originalHigh (ω : (e).Ω) := (U.originalPair F.ξ 1 1 ω).2

theorem originalHigh_meas : Measurable (originalHigh F) :=
  (U.original_meas F.ξ 1 1 F.measurable).snd

theorem originalHigh_lp : MemLp (originalHigh F) 2 (e).law :=
  (U.originalPair_center F.ξ 1 1 F.joint).1.snd

set_option maxHeartbeats 800000 in
theorem freshHigh_law :
    MeasurePreserving (freshHigh F) ((e).law.prod N) ((e).law.map (originalHigh F)) := by
  obtain ⟨Y,hY,hmean⟩ := F.mean
  let H (z : (y.I × unitInterval) × Space n) :=
    highSignal d w j 1 0 (y.X z.1.1 + z.2) +
      warmNoise d w j 1 (Y (z.1.1,(G).pilot z.2,z.1.2))
  have hh : Measurable H := by
    have hw : Measurable (fun z : y.I × unitInterval => y.X z.1) :=
      (measurable_of_finite y.X).comp measurable_fst
    have ht := (highSignal d w j 1 0).continuous_of_finiteDimensional.measurable
    have hr := (restriction d w j).continuous_of_finiteDimensional.measurable
    have hi := (insertion d w (!j)).continuous_of_finiteDimensional.measurable
    have hj := (G).pilot.continuous_of_finiteDimensional.measurable
    exact (ht.comp ((hw.comp measurable_fst).add measurable_snd)).add
      ((hi.comp (hr.comp (hY.comp (measurable_fst.fst.prodMk
        ((hj.comp measurable_snd).prodMk measurable_fst.snd))))).const_smul (1 : ℝ))
  let α := y.p.dist.prod (volume : Measure unitInterval)
  let M (ω : (e).Ω) := ((e).msg ω,F.seed ω)
  have hp := separate_seed F.joint
  have hn : MeasurePreserving (fun z : Space n => √k.θ • z)
      (stdGaussian (Space n)) (normal n k.θ) := ⟨measurable_id.const_smul (√k.θ),rfl⟩
  have hl := ((MeasurePreserving.id α).prod hn).comp hp
  have hH : MeasurePreserving H (α.prod (normal n k.θ)) ((e).law.map (originalHigh F)) := by
    refine ⟨hh,?_⟩
    rw [← hl.map_eq,Measure.map_map hh hl.measurable]
    apply congrArg ((e).law.map)
    funext ω
    change H (M ω,√k.θ • F.ξ ω) = (U.originalPair F.ξ 1 1 ω).2
    rw [FrameClean.Table.originalPair,hmean]
    rfl
  have hk := ((MeasurePreserving.id α).prod (replace_law d w j k.θ)).comp
    ((measurePreserving_prodAssoc α (stdGaussian (Space n)) N).comp
      (hp.prod (MeasurePreserving.id N)))
  have he : freshHigh F = H ∘
      (fun r : (e).Ω × Space q => (M r.1,DirectSim.replace d w j k.θ (F.ξ r.1) r.2)) := by
    funext r
    simp only [freshHigh,H,M,Function.comp_apply,replace_pilot,hmean]
  rw [he]
  exact hH.comp hk

theorem freshHigh_lp : MemLp (freshHigh F) 2 ((e).law.prod N) := by
  have h : MemLp id 2 ((e).law.map (originalHigh F)) := by
    rw [memLp_two_iff_integrable_sq_norm measurable_id.aestronglyMeasurable,
      integrable_map_measure (by fun_prop) (originalHigh_meas F).aemeasurable]
    exact (originalHigh_lp F).norm.integrable_sq
  exact (freshHigh_law F).hasLaw.memLp h

local notation "R" => T.disclosure.experiment

def insertHigh (d : Planes.Decomposition P Q) (w : ℝ) (i : Bool) :
    Space (Fintype.card (parts d w i)) →L[ℝ] Space n :=
  ∑ r, (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin (Fintype.card (parts d w i)) => ℝ) r).smulRight
    (FrameLabel.direct d w i ((Fintype.equivFin (parts d w i)).symm r).val)

def movingWord (a : ℝ) (z : ((R).Ω × (e).Ω) × Space q) :=
  a • insertHigh d w (!j) (freshHigh F (z.1.2,z.2))

theorem movingWord_meas (a : ℝ) : Measurable (movingWord T F a) :=
  ((insertHigh d w (!j)).continuous.measurable.comp
    ((freshHigh_law F).measurable.comp (measurable_fst.snd.prodMk measurable_snd))).const_smul a

theorem movingWord_lp (a : ℝ) :
    MemLp (movingWord T F a) 2 (((R).law.prod (e).law).prod N) := by
  have hp : MeasurePreserving (fun z : ((R).Ω × (e).Ω) × Space q => (z.1.2,z.2))
      (((R).law.prod (e).law).prod N) ((e).law.prod N) :=
    measurePreserving_snd.comp (measurePreserving_prodAssoc _ _ _)
  exact (((freshHigh_lp F).comp_measurePreserving hp).continuousLinearMap_comp
    (insertHigh d w (!j))).const_smul a

end Six.EntranceReal.RealFlow
