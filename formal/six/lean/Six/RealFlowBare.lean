import Six.RealFlowRefresh
import Six.MeanDegradeLive

/-! The retained readings have to be transferred jointly with the
moving high vector. Resampling leaves the common low pilot unchanged. -/

noncomputable section
namespace Six.EntranceReal.RealFlow

open MeasureTheory ProbabilityTheory Letters.Channel GaussianInputs Comparison
  FrameBridge FrameLabel PilotCharge Frames AngleBridge AngleGeometry DirectSim HighShared Real
  FrameClean MeanDegrade
open scoped ENNReal ProbabilityTheory Classical RealInnerProductSpace

variable {n : ℕ} {k : Constants} {v : Reference} {t : Scales k v}
    {P Q : Space n →ₗ[ℝ] Space n} {y : Word n}
    {d : Planes.Decomposition P Q} {w : ℝ} {j : Bool}
    {U : Table t y d w j} (F : U.PilotDraw)

local notation "G" => design d w j y v
local notation "e" => U.disclosure.experiment
local notation "I" => Frames.active d w (!j)
local notation "q" => Fintype.card (↥(I) ⊕ Fin 0)
local notation "N" => normal q k.θ

def freshPair (r : (e).Ω × Space q) := (bare F r.1,freshHigh F r)

def originalPair (ω : (e).Ω) := (bare F ω,originalHigh F ω)

theorem originalPair_meas : Measurable (originalPair F) :=
  (bare_meas F).prodMk (originalHigh_meas F)

set_option maxHeartbeats 1200000 in
theorem freshPair_law :
    MeasurePreserving (freshPair F) ((e).law.prod N) ((e).law.map (originalPair F)) := by
  obtain ⟨Y,hY,hmean⟩ := F.mean
  let H (z : (y.I × unitInterval) × Space n) :=
    ((√v.g • weakMap d w j (weakSignal d w j (y.X z.1.1)),
      √v.g • lowArrange d w j y v (lowSignal d w j y v (y.X z.1.1 + z.2))),
     highSignal d w j 1 0 (y.X z.1.1 + z.2) +
      warmNoise d w j 1 (Y (z.1.1,(G).pilot z.2,z.1.2)))
  have hh : Measurable H := by
    have hw : Measurable (fun z : y.I × unitInterval => y.X z.1) :=
      (measurable_of_finite y.X).comp measurable_fst
    have ht := (highSignal d w j 1 0).continuous_of_finiteDimensional.measurable
    have hr := (restriction d w j).continuous_of_finiteDimensional.measurable
    have hi := (insertion d w (!j)).continuous_of_finiteDimensional.measurable
    have hj := (G).pilot.continuous_of_finiteDimensional.measurable
    have hw' := (weakSignal d w j).continuous_of_finiteDimensional.measurable
    have hu := (lowSignal d w j y v).continuous_of_finiteDimensional.measurable
    refine Measurable.prodMk (Measurable.prodMk ?_ ?_) ?_
    · exact ((weakMap d w j).continuous.measurable.comp
        (hw'.comp (hw.comp measurable_fst))).const_smul (√v.g)
    · exact ((lowArrange d w j y v).continuous.measurable.comp
        (hu.comp ((hw.comp measurable_fst).add measurable_snd))).const_smul (√v.g)
    exact (ht.comp ((hw.comp measurable_fst).add measurable_snd)).add
      ((hi.comp (hr.comp (hY.comp (measurable_fst.fst.prodMk
        ((hj.comp measurable_snd).prodMk measurable_fst.snd))))).const_smul (1 : ℝ))
  let α := y.p.dist.prod (volume : Measure unitInterval)
  let M (ω : (e).Ω) := ((e).msg ω,F.seed ω)
  have hp := separate_seed F.joint
  have hn : MeasurePreserving (fun z : Space n => √k.θ • z)
      (stdGaussian (Space n)) (normal n k.θ) := ⟨measurable_id.const_smul (√k.θ),rfl⟩
  have hl := ((MeasurePreserving.id α).prod hn).comp hp
  have hH : MeasurePreserving H (α.prod (normal n k.θ)) ((e).law.map (originalPair F)) := by
    refine ⟨hh,?_⟩
    rw [← hl.map_eq,Measure.map_map hh hl.measurable]
    apply congrArg ((e).law.map)
    funext ω
    change H (M ω,√k.θ • F.ξ ω) = originalPair F ω
    rw [originalPair,originalHigh,FrameClean.Table.originalPair,hmean]
    rfl
  have hk := ((MeasurePreserving.id α).prod (replace_law d w j k.θ)).comp
    ((measurePreserving_prodAssoc α (stdGaussian (Space n)) N).comp
      (hp.prod (MeasurePreserving.id N)))
  have he : freshPair F = H ∘
      (fun r : (e).Ω × Space q => (M r.1,DirectSim.replace d w j k.θ (F.ξ r.1) r.2)) := by
    funext r
    simp only [freshPair,freshHigh,bare,H,M,Function.comp_apply,replace_pilot,hmean,
      FrameClean.Table.pilotWord,map_add,replace_low]
  rw [he]
  exact hH.comp hk

end Six.EntranceReal.RealFlow
