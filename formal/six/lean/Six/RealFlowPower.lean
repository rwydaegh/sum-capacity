import Six.RealFlowMobile
import Six.RealFlowReceiver
import Six.MeanDegradeInput

/-! The refreshed opposite signal has the prescribed power in both
moving blocks. Only the active coordinates enter these moments. -/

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

local notation "B" => U.disclosure.experiment
local notation "I" => Frames.active d w (!j)
local notation "q" => Fintype.card (↥(I) ⊕ Fin 0)
local notation "μ" => Measure.prod (Measure.prod T.disclosure.experiment.law U.disclosure.experiment.law)
  (normal q k.θ)
local notation "G" => design d w (!j) x v
local notation "ρ" => source x k G T.s h
local notation "a" => s * √v.g
local notation "L" => frameScale x d w (!j) v k b
local notation "J" => MeanDegrade.input x k G T.s L
local notation "Y" => replacement F b J s x (input_meas x k G T.s h L) (input_lp x k G T.s h L)
local notation "R" => Stop.assigned d w (!j)
local notation "E" => FrameLabel.direct d w (!j)
local notation "K" => parts d w (!j)

set_option maxHeartbeats 1300000 in
theorem receiver_power (a₀ : ℝ) {δ : ℝ} (hv : Valid v δ) (he : a₀ = s * √v.g)
    (f : Frame) (j₀ : Row) (hy : (Y).Power R E k v f j₀) :
    (receiver D F a₀).Power R E k v f j₀ := by
  subst a₀
  refine Input.power_of_law R E k v f j₀ ?_ hy
  let L₀ := (B).law.map (originalHigh F)
  let A₀ (z : Space (Fintype.card K)) := (a) • insertHigh d w (!j) z
  have hm : Measurable A₀ := (insertHigh d w (!j)).continuous.measurable.const_smul (a)
  have hi : MeasurePreserving A₀ L₀ (L₀.map A₀) := ⟨hm,rfl⟩
  have hp : MeasurePreserving (movingWord T F a) μ (L₀.map A₀) :=
    hi.comp ((freshHigh_law F).comp
      (measurePreserving_snd.comp (measurePreserving_prodAssoc _ _ _)))
  have hh : MeasurePreserving (originalHigh F) (B).law L₀ := ⟨originalHigh_meas F,rfl⟩
  have hq : MeasurePreserving (fun w => A₀ (originalHigh F w.2))
      ((ρ).prod (B).law) (L₀.map A₀) := hi.comp (hh.comp measurePreserving_snd)
  refine hp.map_eq.trans (hq.map_eq.symm.trans ?_)
  exact congrArg (Measure.map · _) (funext fun w => (mobile_active F b x hv s w).symm)

end Six.EntranceReal.RealFlow
