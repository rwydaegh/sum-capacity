import Six.HighLabels
import Six.DirectSimIndex

/-! # What the enlarged tag determines

All variables here are functions of one draw. The tag need not
recover the transmitted word or the independent noise separately.
-/

noncomputable section
namespace Six.FrameClean.Table

open MeasureTheory ProbabilityTheory Letters.Channel GaussianInputs Comparison
  FrameBridge FrameLabel PilotCharge Frames AngleBridge AngleGeometry DirectSim
open scoped ENNReal ProbabilityTheory Classical RealInnerProductSpace

variable {n : ℕ} {k : Constants} {v : Reference} {t : Scales k v}
    {P Q : Space n →ₗ[ℝ] Space n} {x : Word n}
    {d : Planes.Decomposition P Q} {w : ℝ} {j : Bool}
    (T : Table t x d w j)

local notation "F" => design d w j x v
local notation "e" => T.disclosure.experiment
local notation "I" => active d w (!j)
local notation "S" => weak d w j
local notation "q" => Fintype.card (I ⊕ Fin 0)

variable (L : T.disclosure.experiment.Ω → Tag x (design d w j x v)) (ξ : T.disclosure.experiment.Ω → Space n)

abbrev retained : MeasurableSpace T.TestPoint := MeasurableSpace.comap (T.observed L ξ) inferInstance

theorem obs_meas (hl : Measurable L) (hz : Measurable ξ) : Measurable (T.observed L ξ) := by
  unfold observed HighExtras.tag
  have := T.weakError_meas
  have := T.rotated_meas hz
  fun_prop

theorem obs_known : Measurable[T.retained L ξ] (T.observed L ξ) :=
  comap_measurable _

theorem labels_known (hl : (e).labels = MeasurableSpace.comap L inferInstance) :
    @Measurable _ _ (T.retained L ξ) (e).labels (fun z : T.TestPoint => z.1.1.1) := by
  rw [hl,measurable_comap_iff]
  exact (T.obs_known L ξ).fst.fst

theorem pilot_known (hl : (e).labels = MeasurableSpace.comap L inferInstance)
    (hp : T.knownPilot ξ) {i : d.Index} (hi : i ∉ parts d w j) :
    Measurable[T.retained L ξ] (fun z : T.TestPoint =>
      ⟪FrameLabel.direct d w j i,T.pilotWord ξ z.1.1.1⟫) := by
  let a : ↥((parts d w j)ᶜ : Finset d.Index) := ⟨i,Finset.mem_compl.mpr hi⟩
  let r := Fintype.equivFin ↥((parts d w j)ᶜ : Finset d.Index)
  have he : Measurable (fun z : Space (F).dimK => z (r a)) := by fun_prop
  have hm := he.comp (Measurable.comp hp (T.labels_known L ξ hl))
  change Measurable[T.retained L ξ] (fun z : T.TestPoint =>
    ⟪FrameLabel.direct d w j (r.symm (r a)).val,T.pilotWord ξ z.1.1.1⟫) at hm
  rw [Equiv.symm_apply_apply] at hm
  exact hm

theorem packed_known (i : Fin q) :
    Measurable[T.retained L ξ] (fun z : T.TestPoint =>
      T.weakError z.1.1.1 i + z.1.2 i) ∧
    Measurable[T.retained L ξ] (fun z : T.TestPoint =>
      T.rotated ξ z.1.1.1 i + z.2 i) := by
  have hh : Measurable (fun u : Space q => u i) := by fun_prop
  exact ⟨hh.comp (T.obs_known L ξ).fst.snd,hh.comp (T.obs_known L ξ).snd⟩

theorem mean_coord (hl : (e).labels = MeasurableSpace.comap L inferInstance) (i : I) :
    Measurable[T.retained L ξ] (fun z : T.TestPoint => T.oppositeMean z.1.1.1 i) := by
  have he : Measurable (fun u : V I => u i) := by fun_prop
  exact he.comp (T.mean_known.comp (T.labels_known L ξ hl))

end Six.FrameClean.Table
