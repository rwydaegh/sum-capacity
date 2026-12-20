import Six.HighKnown
import Six.HighAngles
import Six.DirectSimReplace
import Six.HighMask

/-! # The pilot on the sender's own high axes

The new pilot keeps every complementary coordinate of the original
pilot. On the other high axes it uses the newly disclosed reading.
Thus all pilot coordinates except the shared ones are available.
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

def fullPilot (u : T.TestPoint) := x.X ((e).msg u.1.1.1) +
  DirectSim.replace d w j k.θ (ξ u.1.1.1) u.1.2

theorem full_direct (i : Fin l) (u : T.TestPoint) :
    let a := (Fintype.equivFin S).symm i
    ⟪F a.val,T.fullPilot ξ u⟫ =
      T.weakError u.1.1.1 (slot d w j i) + u.1.2 (slot d w j i) +
        T.oppositeMean u.1.1.1 (block d w j a) := by
  let a := (Fintype.equivFin S).symm i
  have he := congrArg (fun z : Space l => z i)
    (replace_weak d w j k.θ (ξ u.1.1.1) u.1.2)
  change ⟪F a.val,DirectSim.replace d w j k.θ (ξ u.1.1.1) u.1.2⟫ =
    u.1.2 (slot d w j i) at he
  have hh : T.weakError u.1.1.1 (slot d w j i) =
      ⟪Frames.hi a.val.1.val (!j),x.X ((e).msg u.1.1.1)⟫ -
      T.oppositeMean u.1.1.1 (block d w j a) :=
    unpack_pack d w j (T.opposite u.1.1.1) i
  change ⟪F a.val,T.fullPilot ξ u⟫ = _
  rw [fullPilot,inner_add_right,he,hh,(weak_geometry d w j a.val a.property).2.1]
  dsimp only [a]
  ring

theorem weak_input (hl : (e).labels = MeasurableSpace.comap L inferInstance)
    {i : d.Index} (hi : i ∈ S) :
    Measurable[T.retained L ξ] (fun u : T.TestPoint => ⟪F i,T.fullPilot ξ u⟫) := by
  let a : ↥S := ⟨i,hi⟩
  let r := Fintype.equivFin S
  have hm := (T.packed_known L ξ (slot d w j (r a))).1.add
    (T.mean_coord L ξ hl (block d w j a))
  have he (u : T.TestPoint) := T.full_direct ξ (r a) u
  dsimp only [r,Equiv.symm_apply_apply] at he
  change Measurable[T.retained L ξ] (fun u : T.TestPoint => ⟪F a.val,T.fullPilot ξ u⟫)
  convert hm using 1
  funext u
  simpa only [Equiv.symm_apply_apply, Pi.add_apply] using he u

theorem input_pilot (hl : (e).labels = MeasurableSpace.comap L inferInstance)
    (hp : T.knownPilot ξ) {i : d.Index} (hi : i ∈ weak d w (!j)) :
    Measurable[T.retained L ξ] (fun u : T.TestPoint => ⟪F i,T.fullPilot ξ u⟫) := by
  have hh := (mem_filter.mp hi).2
  have hn : i ∉ parts d w j := by
    intro ht
    have hu := (mem_filter.mp ht).2
    rw [hh] at hu
    cases j <;> contradiction
  have h₀ : i ∉ S := fun hs => hn (weak_subset d w j hs)
  have he (u : T.TestPoint) : ⟪F i,T.fullPilot ξ u⟫ =
      ⟪F i,T.pilotWord ξ u.1.1.1⟫ := by
    rw [fullPilot,pilotWord,inner_add_right,inner_add_right,replace_other _ _ _ _ _ _ _ h₀]
  simp_rw [he]
  exact T.pilot_known L ξ hl hp hn

theorem own_pilot (hl : (e).labels = MeasurableSpace.comap L inferInstance)
    (hp : T.knownPilot ξ) {i : d.Index} (hi : i ∈ weak d w (!j)) :
    Measurable[T.retained L ξ] (fun u : T.TestPoint => ⟪H i,T.fullPilot ξ u⟫) := by
  have h₁ := T.input_pilot L ξ hl hp hi
  by_cases hm : paired w i.1.val = true
  · have hh := HighAngles.other d w (!j) i hi hm
    rw [Bool.not_not] at hh
    have he := HighAngles.pilot_axis d w (!j) i hi
    rw [Bool.not_not] at he
    simp_rw [he,inner_add_left,real_inner_smul_left]
    exact (h₁.const_mul _).add ((T.weak_input L ξ hl hh).const_mul _)
  · have he := (HighAngles.single d w (!j) i hi hm).2.2
    rw [Bool.not_not] at he
    rw [he]
    exact h₁

end Six.FrameClean.Table
