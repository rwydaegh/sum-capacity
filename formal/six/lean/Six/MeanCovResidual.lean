import Six.MeanCovResidualSelected
import Six.MeanCovResidualKnown
import Six.MeanCovResidualPosterior
import Six.MeanCovBasic

/-! Mixed moments against the conditional residual on the shared axes.
The low pilot is known. In the weak reading, only the rotated error
is charged. -/

noncomputable section
namespace Six.MeanCov

open Letters.Channel FrameLabel HighShared DirectSim

variable {n : ℕ} {P Q : Space n →ₗ[ℝ] Space n} (d : Planes.Decomposition P Q)
    (w : ℝ) (j : Bool)

local notation "m" => Fintype.card (parts d w (!j))
local notation "q" => Fintype.card (parts d w j)

def sharedMap : Space q →L[ℝ] Space m :=
  (insertion d w (!j)).toContinuousLinearMap.comp (restriction d w j).toContinuousLinearMap

theorem sharedMap_bound (z : Space q) : ‖sharedMap d w j z‖^2 ≤ ‖z‖^2 :=
  (HighShared.norm_sq d w (!j) (restriction d w j z)).trans_le (contract d w j z)

theorem warm_eq (z : Space q) : warmNoise d w j 1 z = sharedMap d w j z := by
  exact one_smul ℝ (insertion d w (!j) (restriction d w j z))

end Six.MeanCov

namespace Six.FrameClean.Table

open MeasureTheory ProbabilityTheory Letters.Channel GaussianInputs Comparison
  FrameBridge FrameLabel PilotCharge Frames AngleBridge AngleGeometry DirectSim MeanCov
open scoped ENNReal ProbabilityTheory Classical RealInnerProductSpace

variable {n : ℕ} {k : Constants} {v : Reference} {t : Scales k v}
    {P Q : Space n →ₗ[ℝ] Space n} {x : Word n}
    {d : Planes.Decomposition P Q} {w : ℝ} {j : Bool}
    (T : Table t x d w j) (ξ : T.disclosure.experiment.Ω → Space n)

local notation "F" => design d w j x v
local notation "e" => T.disclosure.experiment
local notation "C" => Design.code F ∘ AngleTerminal.Experiment.msg e
local notation "Y" => Design.symbol F ∘ (C)
local notation "R" => (fun ω => warmNoise d w j 1 (Table.directResidual T ω))
local notation "X" => (fun ω => weakSignal d w j (Word.X x (AngleTerminal.Experiment.msg e ω)))
local notation "L" => (fun ω => lowSignal d w j x v (Table.pilotWord T ξ ω))

theorem shared_error (ω : (e).Ω) : R ω =
    sharedMap d w j ((Y) ω - (e).law[Y | (e).labels] ω) := by
  refine (warm_eq d w j _).trans ?_
  simp only [directResidual,Function.comp_apply,Design.signal,directMean]

theorem low_residual_cross (hz : MeasurePreserving ξ (e).law (stdGaussian (Space n)))
    (hp : T.knownPilot ξ) : cross (e).law L R = 0 := by
  let A : Space (F).dimV →L[ℝ] Space (Fintype.card (parts d w (!j))) := sharedMap d w j
  have he := known_cross A (e).le (T.low_lp ξ hz) T.symbol_lp (T.low_label ξ hp)
  erw [funext T.shared_error]
  exact he

set_option maxHeartbeats 600000 in
theorem residual_cross {z : Row} {f : Frame}
    (hz : MeasurePreserving ξ (e).law (stdGaussian (Space n)))
    (hp : T.knownPilot ξ) (hδ : t.δ ≤ 1)
    (hb : z.eB = T.disclosure.residualPower (highAxis d w (!j)))
    (hf : f.B = Frames.B d w) :
    cross (e).law X R ≤ 2 * (z.eB + k.θ*f.B) := by
  have hx : MemLp X 2 (e).law :=
    T.message_lp.continuousLinearMap_comp (weakSignal d w j).toContinuousLinearMap
  obtain ⟨hi,hc⟩ := T.rotated_cost hz
  have hr := (memLp_two_iff_integrable_sq_norm
    (T.rotated_meas hz.measurable).aestronglyMeasurable).mpr hi
  have hd (u : Space (F).dimV) :
      (∫ ω, ⟪u,(Y) ω - (e).law[Y | (e).labels] ω⟫^2 ∂(e).law) ≤ ‖u‖^2 := by
    simpa only [directResidual,directMean,Function.comp_apply,Design.signal] using
      T.direct_direction hδ u
  let A : Space (F).dimV →L[ℝ] Space (Fintype.card (parts d w (!j))) := sharedMap d w j
  have he := selected_cross A (e).le hx T.symbol_lp hr
    (sharedMap_bound d w j) hd (slot d w j) (T.weak_label ξ hp)
  erw [funext T.shared_error]
  refine (he.trans hc).trans_eq ?_
  rw [hb,hf]
  ring

end Six.FrameClean.Table
