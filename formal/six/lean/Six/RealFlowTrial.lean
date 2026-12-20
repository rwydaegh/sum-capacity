import Six.RealFlowCapture
import Six.RealFlowMobile
import Six.RealFlowPacket
import Six.MeanDegradeStatic

/-! The two signals have the same retained observation and active
translation in law. The resulting equality of the moving powers
requires only the active part of the trial flow. -/

noncomputable section
namespace Six.EntranceReal.RealFlow

open MeasureTheory ProbabilityTheory Letters.Channel GaussianInputs Real
  Comparison Comparison.TwoRows FrameLabel FrameClean MeanDegrade SyncJoin
open scoped Classical RealInnerProductSpace
variable {n : ℕ} {k : Constants} {v : Reference} {t : Scales k v}
    {P Q : Space n →ₗ[ℝ] Space n} {x y : Word n}
    {d : Planes.Decomposition P Q} {w : ℝ} {j : Bool}
    {T : Table t x d w (!j)} {U : Table t y d w j}
    (D : T.PilotDraw) (F : U.PilotDraw) (b : Heats) (s u : ℝ)
    {i z : Row} (h : PilotCharge.Record x k (design d w (!j) x v) T.s v i z)

local notation "A" => T.disclosure.experiment
local notation "B" => U.disclosure.experiment
local notation "I" => Frames.active d w (!j)
local notation "q" => Fintype.card (↥(I) ⊕ Fin 0)
local notation "μ" => Measure.prod (Measure.prod T.disclosure.experiment.law U.disclosure.experiment.law)
  (normal q k.θ)
local notation "γ" => stdGaussian (Space n)
local notation "G" => design d w (!j) x v
local notation "ρ" => source x k G T.s h
local notation "a" => s * √v.g
local notation "P₀" => packet d w (!j) x k v b s u
local notation "L" => frameScale x d w (!j) v k b
local notation "J" => MeanDegrade.input x k G T.s L
local notation "Y" => replacement F b J s x (input_meas x k G T.s h L) (input_lp x k G T.s h L)
local notation "R" => Stop.assigned d w (!j)
local notation "E" => FrameLabel.direct d w (!j)
local notation "K" => parts d w (!j)
local notation "H" => extend R (kept d w k v) (target k v b u)
local notation "β" => extend R (fun _ => 1) (amp k v b u)
local notation "σ" => Stop.axes d w (!j) x v
local notation "Z" => Input.centers Y R E k v b (fun _ => 1) u
local notation "X" => activePart R E ∘ Input.Q Y
local notation "ha" => stop_add d w (!j) x v
local notation "hc" => stop_smul d w (!j) x v

set_option maxHeartbeats 1500000 in
theorem trial_packet {δ : ℝ} (hv : Valid v δ)
    (r : (Source x G × (B).Ω) × Space n) :
    trialInfo E K H Z X r = P₀ ((staticSignal T r.1.1,originalPair F r.1.2),r.2) := by
  let f := (a) • insertHigh d w (!j) (originalHigh F r.1.2)
  have he : activePart R E ((Y).Q r.1) = f := mobile_active F b x hv s r.1
  have hp : (σ ((Y).Q r.1)).1 = s • bare F r.1.2 := by
    let V := extend R (fun _ => 1) (amp k v b b.ell)
    let L₀ := Stop.factors R k v b
    change (σ (s • mobile F b σ ha hc L₀ V r.1)).1 = _
    have hs (z : Space n) : σ (s • z) = s • σ z := hc s z
    rw [hs,Prod.smul_fst,pilot_mobile]
  have hx : σ ((Y).X r.1) = (MeanDegrade.split (slots d w (!j)) (staticSignal T r.1.1).1,
      (staticSignal T r.1.1).2) := stationary_eq U T b hv r.1
  refine Prod.ext ?_ he
  apply (σ).injective
  change σ ((Y).X r.1 + FineRotation.diag E β ((Y).Q r.1) + rest E K (HeatBlocks.rootMap E H r.2)) =
    σ ((σ).symm _)
  erw [capture,MeasurableEquiv.apply_symm_apply,hx,hp,he]
  rfl

set_option maxHeartbeats 1000000 in
theorem shift_law {δ : ℝ} (hv : Valid v δ) (hD : D.Matched) :
    ((μ).prod γ).map (fun r => (Measured.shift D F a b u r,movingWord T F a r.1)) =
      (((ρ).prod (B).law).prod γ).map (trialInfo E K H Z X) := by
  rw [packet_law D F b s u h hD]
  exact congrArg (Measure.map · _) (funext fun r => (trial_packet F b s u h hv r).symm)

end Six.EntranceReal.RealFlow
