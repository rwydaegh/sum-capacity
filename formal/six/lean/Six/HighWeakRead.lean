import Six.HighKnown
import Six.HighAngles

/-! # The noisy weak signal is measured by the enlarged tag

On a paired plane its known part subtracts the matching low pilot
and adds back the conditional mean. On a line the sine vanishes.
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

local notation "F" => FrameLabel.direct d w j
local notation "H" => FrameLabel.direct d w (!j)
local notation "e" => T.disclosure.experiment
local notation "S" => weak d w j
local notation "l" => Fintype.card S
local notation "I" => active d w (!j)

variable (L : T.disclosure.experiment.Ω → Tag x (design d w j x v))
  (ξ : T.disclosure.experiment.Ω → Space n)

theorem weighted_pilot (hl : (e).labels = MeasurableSpace.comap L inferInstance)
    (hp : T.knownPilot ξ) (i : ↥S) :
    Measurable[T.retained L ξ] (fun z : T.TestPoint => Frames.s i.val.1.val *
      ⟪F (partner d w i.val), T.pilotWord ξ z.1.1.1⟫) := by
  by_cases hm : paired w i.val.1.val = true
  · have hh := HighAngles.other d w j i.val i.property hm
    have hu := (mem_filter.mp hh).2
    have hn : partner d w i.val ∉ parts d w j := by
      intro h
      have ha := (mem_filter.mp h).2
      rw [hu] at ha
      cases j <;> contradiction
    exact (T.pilot_known L ξ hl hp hn).const_mul _
  · simp only [(HighAngles.single d w j i.val i.property hm).1,zero_mul]
    exact measurable_const

theorem weak_formula (i : Fin l) (ω : (e).Ω) :
    let a := (Fintype.equivFin S).symm i
    let r := block d w j a
    weakSignal d w j (x.X ((e).msg ω)) i =
      T.rotated ξ ω (slot d w j i) + Frames.c a.val.1.val * T.oppositeMean ω r -
        Frames.s a.val.1.val * ⟪F (partner d w a.val), T.pilotWord ξ ω⟫ := by
  let a := (Fintype.equivFin S).symm i
  let r := block d w j a
  let b := a.val.1.val
  have hh : T.rotated ξ ω (slot d w j i) =
      Frames.s b * Real.sqrt k.θ * ⟪lo b (!j),ξ ω⟫ +
        Frames.c b * (⟪Frames.hi b (!j),x.X ((e).msg ω)⟫ - T.oppositeMean ω r) := by
    exact unpack_pack d w j (HighTilt.mix d w j k.θ (ξ ω) (T.opposite ω)) i
  dsimp only
  rw [hh]
  change ⟪H a.val,x.X ((e).msg ω)⟫ = _
  rw [HighAngles.low_axis d w j a.val a.property,inner_sub_left,real_inner_smul_left,
    real_inner_smul_left,(weak_geometry d w j a.val a.property).2.1,pilotWord,
    inner_add_right,real_inner_smul_right]
  by_cases hm : paired w a.val.1.val = true
  · have he := (weak_geometry d w (!j) _ (HighAngles.other d w j a.val a.property hm)).2.2
    rw [Bool.not_not] at he
    rw [he]
    change Frames.c b * ⟪Frames.hi b (!j),x.X ((e).msg ω)⟫ -
      Frames.s b * ⟪lo b (!j),x.X ((e).msg ω)⟫ =
      Frames.s b * Real.sqrt k.θ * ⟪lo b (!j),ξ ω⟫ +
        Frames.c b * (⟪Frames.hi b (!j),x.X ((e).msg ω)⟫ - T.oppositeMean ω r) +
        Frames.c b * T.oppositeMean ω r - Frames.s b * (⟪lo b (!j),x.X ((e).msg ω)⟫ +
          Real.sqrt k.θ * ⟪lo b (!j),ξ ω⟫)
    ring
  · have he := (HighAngles.single d w j a.val a.property hm).1
    dsimp only [b,r,a] at *
    rw [he]
    ring

end Six.FrameClean.Table
