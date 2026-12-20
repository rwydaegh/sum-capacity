import Six.OutputErrorSplit
import Six.SyncJoinPilot
import Six.LowConditional
import Six.OutputSecondDirect

/-! # The pilot state before the high and mean readings -/

noncomputable section
namespace Six.OutputError.Pilot

open Letters Letters.Channel MeasureTheory ProbabilityTheory InformationTheory Real
  PilotCharge Comparison
open scoped ENNReal ProbabilityTheory RealInnerProductSpace

variable {n : ℕ} (x : Word n) (k : Constants) (F : Design x) (s : Labels x k F)
    {v : Reference} {i j : Row} (h : PilotCharge.Record x k F s v i j)
    (S : Finset (Fin F.dimK))

local notation "I" => Fin F.dimK ⊕ Fin F.dimV
local notation "U" => Space (Fintype.card (Sᶜ : Finset (Fin F.dimK)))
local notation "V" => Space (Fintype.card S)
local notation "A" => Space F.dimV
local notation "e" => EuclideanSpace.basisFun (Fin F.dimK) ℝ
local notation "ρ" => SyncJoin.source x k F s h
local notation "P" => SyncJoin.pilot x k F

abbrev CleanState := (SyncJoin.Source x F × U) × A

def cleanLaw := ((ρ).prod (stdGaussian U)).prod (stdGaussian A)

instance clean_law_probability : IsProbabilityMeasure (cleanLaw x k F s h S) := by
  unfold cleanLaw
  infer_instance

def cleanHigh (z : CleanState x F S) := hiData e S P z.1

def cleanSide (z : CleanState x F S) :=
  (loData e S P (1-k.θ) z.1,F.symbol z.1.1.2.2 + z.2)

def cleanTag (z : CleanState x F S) : Tag x F := (z.1.1.1,z.1.1.2.1)

def selected : Finset I := S.map ⟨Sum.inl,fun _ _ h' => Sum.inl.inj h'⟩

local notation "J" => selected x F S
local notation "N" => GaussianInputs.normal

def Physical (p t : ℝ) : Prop :=
  ∃ (f : Space (Fintype.card J) ≃ᵐ V)
    (g : Space (Fintype.card ((J)ᶜ : Finset I)) ≃ᵐ U × A),
    (N (Fintype.card J) (p+t)).map f = N (Fintype.card S) (p+t) ∧
    (LowConditional.joint (terminalAxes x F) x.p x.X J
      (fun l => if l ∈ J then t else 1)).map
        ((MeasurableEquiv.prodComm).trans (f.prodCongr g)) =
      HeatShift.observation (cleanLaw x k F s h S) (cleanHigh x k F S) (cleanSide x k F S)
        (N (Fintype.card S) (t-k.θ))

theorem clean_high_meas : Measurable (cleanHigh x k F S) :=
  (FrameLabel.project e S).continuous_of_finiteDimensional.measurable.comp
    ((SyncJoin.pilot_meas x k F).comp measurable_fst.fst)

theorem clean_side_meas : Measurable (cleanSide x k F S) :=
  ((((FrameLabel.project e Sᶜ).continuous_of_finiteDimensional.measurable.comp
    ((SyncJoin.pilot_meas x k F).comp measurable_fst.fst))).add
      (measurable_fst.snd.const_smul (√(1-k.θ)))).prodMk
    (((measurable_of_finite F.symbol).comp measurable_fst.fst.snd.snd).add measurable_snd)

theorem clean_tag_meas : Measurable (cleanTag x F S) :=
  measurable_fst.fst.fst.prodMk measurable_fst.fst.snd.fst

theorem clean_high_lp : MemLp (cleanHigh x k F S) 2 (cleanLaw x k F s h S) :=
  (((SyncJoin.pilot_lp x k F s h).comp_fst (stdGaussian U)).comp_fst (stdGaussian A)).continuousLinearMap_comp
    (FrameLabel.project e S).toContinuousLinearMap

end Six.OutputError.Pilot
