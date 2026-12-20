import Six.FrameMeasured
import Six.AngleTerminal

/-!
# Shared and single-user residuals

Both conditional means are taken given the same observation. Its
arguments are the finite message, the own-frame Gaussian and an
independent random seed. The seed can include other noise coordinates.
-/

noncomputable section

namespace Six.FrameBridge

open MeasureTheory ProbabilityTheory Letters.Channel AngleBridge AngleGeometry Comparison
open Frames

variable {n : ℕ} {P Q : Space n →ₗ[ℝ] Space n}

/-- A randomized label and the information disclosed together with it. -/
structure Disclosure (x : Word n) (d : Planes.Decomposition P Q) (w : ℝ) (j : Bool) where
  U : Type
  L : Type
  [spaceU : MeasurableSpace U]
  [spaceL : MeasurableSpace L]
  seed : Measure U
  [prob : IsProbabilityMeasure seed]
  read : (x.I × V (active d w j)) × U → L
  measurable : Measurable read

attribute [instance] Disclosure.spaceU Disclosure.spaceL Disclosure.prob

namespace Disclosure

variable {x : Word n} {d : Planes.Decomposition P Q} {w : ℝ} {j : Bool}
    (l : Disclosure x d w j)

def experiment := AngleTerminal.experiment x d w j l.seed l.read l.measurable

variable {ι : Type} [Fintype ι] (a : ι → Space n)

def residualPower : ℝ :=
  let e := l.experiment
  let z := axes x a ∘ e.msg
  ∫ ω, ‖z ω - e.law[z | e.labels] ω‖^2 ∂e.law

theorem residualPower_nonneg : 0 ≤ l.residualPower a :=
  integral_nonneg fun _ => sq_nonneg _

theorem residual_integrable :
    let e := l.experiment
    let z := axes x a ∘ e.msg
    Integrable (fun ω => ‖z ω - e.law[z | e.labels] ω‖^2) e.law := by
  let e := l.experiment
  have hm : MemLp (axes x a ∘ e.msg) 2 e.law := by
    rw [memLp_two_iff_integrable_sq_norm
      ((measurable_of_finite (axes x a)).comp e.msg_meas).aestronglyMeasurable]
    change Integrable ((fun i => ‖axes x a i‖^2) ∘ e.msg) e.law
    rw [← integrable_map_measure (measurable_of_finite _).aestronglyMeasurable
      e.msg_meas.aemeasurable]
    let : IsProbabilityMeasure (e.law.map e.msg) :=
      (Measure.isProbabilityMeasure_map_iff e.msg_meas.aemeasurable).mpr inferInstance
    exact Integrable.of_finite
  have hr := hm.sub (hm.condExp (m := e.labels) (by norm_num))
  exact (memLp_two_iff_integrable_sq_norm hr.aestronglyMeasurable).mp hr

variable (k : Constants) (v : Reference) (i : Row)

/-- The B residual is measured in the opposite sender's high axes.
The E residual and the terminal conditional mean use the common axes. -/
def update : Row :=
  { i with
    mom := { i.mom with
      e := l.residualPower (AngleTerminal.shared d w j) - nE d w * (v.g * v.r) }
    eB := l.residualPower (highAxis d w (!j))
    heB := l.residualPower_nonneg _
    G := l.experiment.G k v (highAxis d w j)
    hG := mul_nonneg zero_le_two ENNReal.toReal_nonneg }

theorem pilot : Pilot x k v (highAxis d w j) (l.update k v i).G :=
  l.experiment.pilot k v (highAxis d w j)

end Disclosure

end Six.FrameBridge
