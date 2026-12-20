import Six.RealFlowScale
import Six.RealFlowInsert
import Six.MeanDegradeMobile
import Six.MeanDegradeFlow
import Six.EntranceRealActive

/-! The active coordinates of the trial moving signal are the high
part of the unrefreshed opposite sender, in physical units. -/

noncomputable section
namespace Six.EntranceReal.RealFlow

open MeasureTheory ProbabilityTheory Letters.Channel Real FrameBridge Frames
  Comparison Comparison.TwoRows FrameLabel Finset FrameClean MeanDegrade HeatBlocks
open scoped ENNReal Classical RealInnerProductSpace

variable {n : ℕ} {k : Constants} {v : Reference} {t : Scales k v}
    {P Q : Space n →ₗ[ℝ] Space n} {y : Word n}
    {d : Planes.Decomposition P Q} {w : ℝ} {j : Bool}
    {U : Table t y d w j} (F : U.PilotDraw) (b : Heats)
    {Ω : Type} (x : Word n)

local notation "σ" => Stop.axes d w (!j) x v
local notation "ha" => stop_add d w (!j) x v
local notation "hc" => stop_smul d w (!j) x v
local notation "row" => Stop.assigned d w (!j)
local notation "E" => FrameLabel.direct d w (!j)
local notation "H" => Stop.factors row k v b
local notation "V" => extend row (fun _ => 1) (amp k v b b.ell)
local notation "e" => U.disclosure.experiment
local notation "Q₀" => mobile (Ω := Ω) F b σ ha hc H V
local notation "S" => parts d w (!j)

local notation "L" => Fintype.equivFin S

theorem mobile_part {δ : ℝ} (hv : Valid v δ) (z : Ω × (e).Ω) :
    project E S (Q₀ z) = √v.g • originalHigh F z.2 := by
  ext r
  let i := (L).symm r
  have he := Measured.assigned_axis d w (!j) r
  change ⟪E i.val,Q₀ z⟫ = _
  rw [mobile_coord F b σ ha hc row hv (fun _ => rfl) z i.val i.property _ he]
  have hi : (L) ⟨i.val,i.property⟩ = r := (L).apply_symm_apply r
  rw [hi,PiLp.smul_apply,smul_eq_mul]
  exact unscale_original F b hv z.2 r

theorem mobile_active {δ : ℝ} (hv : Valid v δ) (s : ℝ) (z : Ω × (e).Ω) :
    activePart row E (s • Q₀ z) =
      (s * √v.g) • insertHigh d w (!j) (originalHigh F z.2) := by
  rw [map_smul,active_project,mobile_part F b x hv,map_smul,smul_smul]

end Six.EntranceReal.RealFlow
