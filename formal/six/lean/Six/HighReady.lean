import Six.HighRead
import Six.HighOwn
import Six.HighRestore
import Six.DirectSimReadings

/-! # The common observation retained by the coupling

The weak signal, the own pilot, the conditional mean and the
low reading are all functions of the enlarged tag. The Gaussian
partner therefore stays independent of their joint value.
-/

noncomputable section
namespace Six.FrameClean.Table

open MeasureTheory ProbabilityTheory Letters.Channel GaussianInputs Comparison
  FrameBridge FrameLabel PilotCharge Frames AngleBridge AngleGeometry DirectSim Finset
open scoped ENNReal ProbabilityTheory Classical RealInnerProductSpace

variable {n : ℕ} {k : Constants} {v : Reference} {t : Scales k v}
    {P Q : Space n →ₗ[ℝ] Space n} {x : Word n}
    {d : Planes.Decomposition P Q} {w : ℝ} {j : Bool}
    (T : Table t x d w j)

local notation "F" => design d w j x v
local notation "H" => FrameLabel.direct d w (!j)
local notation "e" => T.disclosure.experiment
local notation "A" => parts d w (!j)
local notation "M" => Fintype.card A

variable (L : T.disclosure.experiment.Ω → Tag x (design d w j x v))
  (ξ : T.disclosure.experiment.Ω → Space n)

theorem high_known (hl : (e).labels = MeasurableSpace.comap L inferInstance)
    (hp : T.knownPilot ξ) (a : ℝ) :
    Measurable[T.retained L ξ] (fun u => highSignal d w j a 0 (T.fullPilot ξ u)) := by
  let : MeasurableSpace T.TestPoint := T.retained L ξ
  apply (MeasurableEquiv.toLp 2 _).measurable.comp
  refine Measurable.of_eval (fun i => ?_)
  let r := (Fintype.equivFin A).symm i
  have he (u : T.TestPoint) :
      highSignal d w j a 0 (T.fullPilot ξ u) i =
        DirectSim.scale d w j a 0 i * ⟪H r.val,T.fullPilot ξ u⟫ :=
    HighShared.diag_apply (DirectSim.scale d w j a 0)
      (FrameLabel.project H A (T.fullPilot ξ u)) i
  change Measurable (fun u : T.TestPoint => highSignal d w j a 0 (T.fullPilot ξ u) i)
  simp_rw [he]
  by_cases hh : i ∈ FrameCleanRef.shared d w (!j)
  · simp only [DirectSim.scale,ite_eq_left hh,zero_mul]
    exact measurable_const
  have hm := mem_compl.mpr hh
  rw [FrameCleanRef.shared_compl] at hm
  have h : r.val ∈ weak d w (!j) := mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hm).2⟩
  exact (T.own_pilot L ξ hl hp h).const_mul _

theorem low_known (hl : (e).labels = MeasurableSpace.comap L inferInstance)
    (hp : T.knownPilot ξ) :
    Measurable[T.retained L ξ] (fun u => lowSignal d w j x v (T.fullPilot ξ u)) := by
  let J := TerminalRows.lowSet x d w j v
  let hJ := TerminalRows.selected x d w j v
  have he (u : T.TestPoint) : lowSignal d w j x v (T.fullPilot ξ u) =
      (HotAxes.pilotSplit x F J hJ ((F).pilot (T.pilotWord ξ u.1.1.1))).2 := by
    refine (HotAxes.low_signal x F J hJ _).trans ?_
    rw [fullPilot,pilotWord,map_add (F).pilot,map_add (F).pilot,replace_pilot]
  simp_rw [he]
  exact ((HotAxes.pilotSplit x F J hJ).measurable.comp
    (Measurable.comp hp (T.labels_known L ξ hl))).snd

end Six.FrameClean.Table
