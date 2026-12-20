import Six.HighWeakRead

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

def weakReading (u : T.TestPoint) := weakSignal d w j (x.X ((e).msg u.1.1.1)) +
  DirectSim.unpack d w j u.2

theorem weak_known (hl : (e).labels = MeasurableSpace.comap L inferInstance)
    (hp : T.knownPilot ξ) : Measurable[T.retained L ξ] T.weakReading := by
  let : MeasurableSpace T.TestPoint := T.retained L ξ
  apply (MeasurableEquiv.toLp 2 _).measurable.comp
  refine Measurable.of_eval (fun i => ?_)
  let a := (Fintype.equivFin S).symm i
  have he (u : T.TestPoint) :
      T.weakReading u i =
        ((T.rotated ξ u.1.1.1 (slot d w j i) + u.2 (slot d w j i)) +
          Frames.c a.val.1.val * T.oppositeMean u.1.1.1 (block d w j a)) -
          Frames.s a.val.1.val * ⟪F (partner d w a.val), T.pilotWord ξ u.1.1.1⟫ := by
    change weakSignal d w j (x.X ((e).msg u.1.1.1)) i + u.2 (slot d w j i) = _
    rw [T.weak_formula ξ i u.1.1.1]
    dsimp only [a]
    ring
  change Measurable (fun u : T.TestPoint => T.weakReading u i)
  simp_rw [he]
  exact ((T.packed_known L ξ (slot d w j i)).2.add
    ((T.mean_coord L ξ hl (block d w j a)).const_mul _)).sub (T.weighted_pilot L ξ hl hp a)

end Six.FrameClean.Table
