import Six.HighMask
import Six.HighMeasured

/-! # Restoring the conditional mean on the common axes

The compressed conditional mean is the one used in the terminal
word. In the actual observation the mean cancels, leaving the
original input plus the projected independent increment.
-/

noncomputable section
namespace Six.HighShared

open Letters.Channel GaussianInputs MeasureTheory ProbabilityTheory Comparison
  FrameBridge FrameLabel PilotCharge Frames AngleBridge AngleGeometry Finset
  DirectSim FrameClean
open scoped RealInnerProductSpace Classical

variable {n : ℕ} {P Q : Space n →ₗ[ℝ] Space n} (d : Planes.Decomposition P Q)
    (w : ℝ) (j : Bool) (x : Word n) (v : Reference)

local notation "F" => design d w j x v
local notation "R" => restriction d w j
local notation "E" => AngleTerminal.indices d w
local notation "sizeE" => Fintype.card E

theorem same_axis (i : Fin sizeE) :
    AngleTerminal.shared d w (!j) i = AngleTerminal.shared d w j i := by
  let a := (Fintype.equivFin E).symm i
  have hh := (mem_filter.mp a.property).2
  have hc := common_axis d w a.val (by rw [hh])
  cases j
  · exact hc.symm
  · exact hc

theorem both (z : Space n) :
    restriction d w (!j) ((design d w (!j) x v).part z) = R ((F).part z) := by
  ext i
  rw [selected,selected,same_axis]

theorem single (a c : ℝ) (z : Space n) :
    highSignal d w j a c z = highSignal d w j a 0 z +
      c • insertion d w (!j) (R ((F).part z)) := by
  rw [signal d w j x v,both]

variable {d w j x v} {k : Constants} {t : Scales k v}
    (T : Table t x d w j)

local notation "e" => T.disclosure.experiment

theorem conditional :
    R ∘ T.directMean =ᵐ[(e).law] (e).mean := by
  let L := (R).toContinuousLinearMap
  let C := (F).symbol ∘ ((F).code ∘ (e).msg)
  have hc : Integrable C (e).law := Integrable.of_finite.comp_measurable
    ((measurable_of_finite (F).code).comp (e).msg_meas)
  have he : L ∘ C = axes x (AngleTerminal.shared d w j) ∘ (e).msg := by
    funext ω
    change R ((F).symbol ((F).code ((e).msg ω))) = _
    rw [Design.signal]
    ext i
    exact selected d w j x v _ i
  have h := L.comp_condExp_comm (m := (e).labels) hc
  erw [he] at h
  exact h

theorem restore (u : (e).Ω × Space (F).dimV) :
    R (T.directMean u.1) + R (T.shifted u) =
      R ((F).part (x.X ((e).msg u.1))) + R u.2 := by
  unfold Table.shifted
  erw [map_add,map_sub]
  abel

end Six.HighShared
