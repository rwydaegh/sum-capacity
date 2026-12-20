import Six.MeanDegradeFlow

/-! The two retained components of the replacement are unaffected by
inverse scaling or by the change in amplitude. -/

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

theorem pilot_mobile (z : Ω × (e).Ω) : (σ (Q₀ z)).1 = bare F z.2 := by
  let r := (σ).symm (opposite F b z.2)
  have he : (σ r).1 = bare F z.2 := by
    unfold r
    rw [MeasurableEquiv.apply_symm_apply]
    rfl
  refine Eq.trans (Stop.pilot_eq d w (!j) x v ?_) he
  intro i hi
  change ⟪E i,FineRotation.diag E (fun j => ((V) j)⁻¹) (inverseRoot E H r)⟫ = _
  rw [FineRotation.diag_inner,inverseRoot,FineRotation.diag_inner]
  simp [Stop.factors,extend,hi]

theorem pilot_diag (u : ℝ) (z : Space n) :
    (σ (FineRotation.diag E (extend row (fun _ => 1) (amp k v b u)) z)).1 = (σ z).1 := by
  refine Stop.pilot_eq d w (!j) x v ?_
  intro i hi
  simp only [FineRotation.diag_inner,extend,hi,one_mul]

theorem pilot_noise (u : ℝ) (z : Space n) :
    (σ (rootMap E (extend row (kept d w k v) (target k v b u)) z)).1 =
      (√v.g • (σ z).1.1,√(v.g*(1-k.θ)) • (σ z).1.2) := by
  refine Prod.ext ?_ ?_
  · ext l
    rw [Stop.axes_left,PiLp.smul_apply,Stop.axes_left,rootMap,FineRotation.diag_inner,
      smul_eq_mul]
    have he := private_end d w (!j) k v b l
    simp only [extend,Stop.private_none] at he ⊢
    rw [he]
  · ext l
    rw [Stop.axes_low,PiLp.smul_apply,Stop.axes_low,rootMap,FineRotation.diag_inner,
      smul_eq_mul]
    have he := common_end d w (!j) k v b l
    simp only [extend,Stop.common_none] at he ⊢
    rw [he]

end Six.EntranceReal.RealFlow
