import Six.AngleBridge

/-! Marginal law of the pilot within the terminal observation. -/

noncomputable section
namespace Six.FrameBridge

open MeasureTheory Letters.Channel AngleBridge Comparison

variable {n : ℕ} (x : Word n) (k : Constants) (v : Reference)

/-- A terminal law at the high heat with its pilot in selected coordinates. -/
def Pilot {ι : Type} [Fintype ι] (a : ι → Space n) (G : ℝ) : Prop :=
  ∃ (m : ℕ) (j : ι ↪ Fin m) (ν : Measure (Space m)),
    IsProbabilityMeasure ν ∧ Integrable (fun z => ‖z‖^2) ν ∧
    ν.map (select j) = pilot (blockLaw x a) (PhasePrice.P0 v.g v.s) k.θ ∧ G = terminal ν

end Six.FrameBridge
