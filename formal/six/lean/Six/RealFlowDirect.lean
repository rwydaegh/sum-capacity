import Six.HighJointLaw
import Six.SyncJoinPilot

/-! The retained direct pilot and the posterior mean have exactly
the law of the two inputs used by the terminal comparison. -/

noncomputable section
namespace Six.EntranceReal.RealFlow

open MeasureTheory ProbabilityTheory Letters.Channel Comparison PilotCharge FrameLabel
  FrameClean SyncJoin Real
open scoped ProbabilityTheory

variable {n : ℕ} {k : Constants} {v : Reference} {t : Scales k v}
    {P Q : Space n →ₗ[ℝ] Space n} {x : Word n}
    {d : Planes.Decomposition P Q} {w : ℝ} {j : Bool}
    {T : Table t x d w j} (D : T.PilotDraw) {i z : Row}
    (h : PilotCharge.Record x k (design d w j x v) T.s v i z)

local notation "F" => design d w j x v
local notation "e" => T.disclosure.experiment

def ownSignal (ω : (e).Ω) := ((F).pilot (T.pilotWord D.ξ ω),T.directMean ω)

def staticSignal (T : Table t x d w j) (r : Source x F) :=
  (SyncJoin.pilot x k F r,tagMean x k F T.s (r.1,r.2.1))

theorem ownSignal_meas : Measurable (ownSignal D) :=
  ((F).pilot.continuous_of_finiteDimensional.measurable.comp
    (((measurable_of_finite x.X).comp (e).msg_meas).add (D.measurable.const_smul (√k.θ)))).prodMk
      T.directMean_meas

include h in
theorem staticSignal_meas : Measurable (staticSignal T) :=
  (pilot_meas x k F).prodMk ((tagMean_meas x k F T.s h).comp
    (measurable_fst.prodMk measurable_snd.fst))

set_option maxHeartbeats 850000 in
theorem ownSignal_law (hD : D.Matched) :
    MeasurePreserving (ownSignal D) (e).law ((source x k F T.s h).map (staticSignal T)) := by
  obtain ⟨L,hL,hlabels,hjoint,hpilot⟩ := hD
  let C := (F).code ∘ (e).msg
  have hc : Measurable C := (measurable_of_finite (F).code).comp (e).msg_meas
  have hj : (e).law.map (fun ω => (L ω,C ω)) = hotJoint x k F T.s h := hjoint
  have hm : T.directMean =ᵐ[(e).law] tagMean x k F T.s ∘ L := by
    unfold FrameClean.Table.directMean
    rw [hlabels]
    exact conditional_symbol x k F T.s h (e).law hL hc hj
  have hp : MeasurePreserving MeasurableEquiv.prodAssoc
      (hotJoint x k F T.s h) (source x k F T.s h) :=
    ⟨MeasurableEquiv.prodAssoc.measurable,Measure.compProd_assoc'⟩
  have hh : MeasurePreserving (fun ω => (L ω,C ω)) (e).law (hotJoint x k F T.s h) :=
    ⟨hL.prodMk hc,hj⟩
  have hs : MeasurePreserving (staticSignal T) (source x k F T.s h)
      ((source x k F T.s h).map (staticSignal T)) := ⟨staticSignal_meas h,rfl⟩
  refine ⟨ownSignal_meas D,(Measure.map_congr ?_).trans (hs.comp (hp.comp hh)).map_eq⟩
  filter_upwards [hm] with ω hw
  change ((F).pilot (T.pilotWord D.ξ ω),T.directMean ω) =
    (√k.θ • (L ω).1,tagMean x k F T.s (L ω))
  rw [hpilot,smul_inv_smul₀ (sqrt_pos.mpr t.θ_pos).ne',hw]
  rfl

end Six.EntranceReal.RealFlow
