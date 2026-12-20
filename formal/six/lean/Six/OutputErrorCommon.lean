import Six.OutputErrorCanonical
import Six.OutputErrorWord

/-! # A common coupling for the predictor and the changed basis

The discarded coordinates of the second pilot noise are independent
of both the predictor and its target. The private noise is sampled
separately, before either high innovation in receiver order.
-/

noncomputable section
namespace Six.OutputError.Pilot

open Letters Letters.Channel MeasureTheory ProbabilityTheory Smoothed Real PilotCharge
  Comparison LowAxes
open scoped ENNReal ProbabilityTheory RealInnerProductSpace

section

variable {α β δ : Type} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace δ]
    (μ : Measure α) (ν : Measure β) (ρ : Measure δ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]

theorem flip_law :
    MeasurePreserving (fun z => ((z.1.1,z.2),z.1.2)) ((μ.prod ν).prod ρ) ((μ.prod ρ).prod ν) :=
  (measurePreserving_prodAssoc μ ρ ν).symm.comp
    (((MeasurePreserving.id μ).prod Measure.measurePreserving_swap).comp
      (measurePreserving_prodAssoc μ ν ρ))

theorem move_law :
    MeasurePreserving (fun z => (((z.1.1.1,z.2),z.1.1.2),z.1.2))
      (((μ.prod ν).prod ν).prod ρ) (((μ.prod ρ).prod ν).prod ν) :=
  ((flip_law μ ν ρ).prod (MeasurePreserving.id ν)).comp (flip_law (μ.prod ν) ν ρ)

theorem reorder_law :
    MeasurePreserving (fun z => ((((z.1.1.1.1,z.2),z.1.2),z.1.1.1.2),z.1.1.2))
      ((((μ.prod ν).prod ν).prod ρ).prod ρ) ((((μ.prod ρ).prod ρ).prod ν).prod ν) :=
  (((flip_law μ ρ ρ).prod (MeasurePreserving.id ν)).prod (MeasurePreserving.id ν)).comp
    ((move_law (μ.prod ρ) ν ρ).comp ((move_law μ ν ρ).prod (MeasurePreserving.id ρ)))

end

variable {n b : ℕ} (x : Word n) (k : Constants) (F : Design x) (s : Labels x k F)
    {v : Reference} {i j : Row} (h : PilotCharge.Record x k F s v i j)
    (S : Finset (Fin F.dimK))

local notation "U" => Space (Fintype.card (Sᶜ : Finset (Fin F.dimK)))
local notation "V" => Space (Fintype.card S)
local notation "B" => Space b
local notation "A" => Space F.dimV
local notation "E" => Space F.dimK
local notation "e" => EuclideanSpace.basisFun (Fin F.dimK) ℝ
local notation "ρ" => SyncJoin.source x k F s h
local notation "θ₀" => (1-k.θ)
local notation "Ω" => SyncJoin.Source x F
local notation "γ" => stdGaussian B
local notation "η" => stdGaussian A
local notation "δ" => stdGaussian E
local notation "L" => LowAxes.split e S
local notation "ν" => trials x k F s h θ₀
local notation "μ" => cleanLaw x k F s h S

abbrev Common := (((Ω × E) × E) × A) × A

def commonLaw := ((((ρ).prod δ).prod δ).prod η).prod η

instance common_probability : IsProbabilityMeasure (commonLaw x k F s h) := by
  unfold commonLaw
  infer_instance

def trialsRead (z : Common x F) := ((scaleSample θ₀ z.1.1.1,z.1.1.2),z.1.2)

theorem trials_read_law :
    MeasurePreserving (trialsRead x k F) (commonLaw x k F s h) (((ν).prod δ).prod η) :=
  (((scale_sample_law ρ θ₀).prod (MeasurePreserving.id δ)).prod (MeasurePreserving.id η)).comp
    measurePreserving_fst

variable (R : Space (Fintype.card S) ≃ₗᵢ[ℝ] Space b)

def canonicalRead (z : Common x F) :=
  (((((z.1.1.1.1,(L z.1.1.1.2).1),z.2),z.1.2),R (L z.1.1.1.2).2),R (L z.1.1.2).2)

theorem canonical_read_law :
    MeasurePreserving (canonicalRead x F S R) (commonLaw x k F s h)
      ((((μ).prod η).prod γ).prod γ) := by
  let M := (ρ).prod (stdGaussian U)
  have he : MeasurePreserving R (stdGaussian V) γ :=
    ⟨R.continuous.measurable,stdGaussian_map R⟩
  have hh : MeasurePreserving (fun z => R (L z).2) δ γ :=
    he.comp (measurePreserving_snd.comp (standard e S))
  have hl := ((MeasurePreserving.id M).prod he).comp (separate_law e S ρ)
  exact (reorder_law M γ η).comp
    (((hl.prod hh).prod (MeasurePreserving.id η)).prod (MeasurePreserving.id η))

end Six.OutputError.Pilot
