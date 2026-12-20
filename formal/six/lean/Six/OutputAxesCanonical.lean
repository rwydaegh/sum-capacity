import Six.OutputErrorCanonical
import Six.OutputErrorSamples
import Six.OutputSecondTable
import Six.MeanDegradeCenter

/-! A common space for the clean pilot and the two further disclosures.
The posterior letter and the private Gaussian remain separate variables. -/

noncomputable section
namespace Six.OutputSecond.Canonical

open Letters Letters.Channel MeasureTheory ProbabilityTheory Real
  PilotCharge Comparison OutputError.Pilot
open scoped ENNReal ProbabilityTheory RealInnerProductSpace

variable {n : ℕ} (y : Word n) (k : Constants) (G : Design y) (s : Labels y k G)
    {v : Reference} {i j : Row} (h : PilotCharge.Record y k G s v i j)
    (S : Finset (Fin G.dimK)) (b : ℕ)

local notation "A" => Space G.dimV
local notation "U" => Space (Fintype.card (Sᶜ : Finset (Fin G.dimK)))
local notation "V" => Space (Fintype.card S)
local notation "B" => Space b
local notation "L" => Tag y G
local notation "γ" => stdGaussian B
local notation "η" => stdGaussian A
local notation "ν" => cleanLaw y k G s h S
local notation "e" => EuclideanSpace.basisFun (Fin G.dimK) ℝ

abbrev Base := CleanState y G S × A
abbrev State := (Base y G S × B) × B
abbrev Side := U × B × A

def sample := (((ν).prod η).prod γ).prod γ

instance sample_probability : IsProbabilityMeasure (sample y k G s h S b) := by
  unfold sample
  infer_instance

local notation "Ω" => State y G S b
local notation "μ" => sample y k G s h S b
local notation "T" => Side y G S b

def label (z : Ω) : L := cleanTag y G S z.1.1.1
def letter (z : Ω) := z.1.1.1.1.1.2.2
def privateNoise (z : Ω) := z.1.1.1.2

theorem label_meas : Measurable (label y G S b) :=
  (clean_tag_meas y G S).comp measurable_fst.fst.fst

theorem letter_meas : Measurable (letter y G S b) :=
  measurable_fst.fst.fst.fst.fst.snd.snd

theorem private_meas : Measurable (privateNoise y G S b) := measurable_fst.fst.fst.snd

theorem label_law : MeasurePreserving (label y G S b) μ
    (tagLaw y k G s h.measurable_weight) := by
  have ht : MeasurePreserving (fun z : Ω => z.1.1.1.1.1) μ (SyncJoin.source y k G s h) :=
    measurePreserving_fst.comp (measurePreserving_fst.comp (measurePreserving_fst.comp
      (measurePreserving_fst.comp measurePreserving_fst)))
  exact (MeanDegrade.tags y k G s h).comp ht

theorem private_law : MeasurePreserving (privateNoise y G S b) μ η :=
  measurePreserving_snd.comp (measurePreserving_fst.comp
    (measurePreserving_fst.comp measurePreserving_fst))

variable {b}
variable (E : Space (Fintype.card S) ≃ₗᵢ[ℝ] Space b) (D ξ : ℝ)

def early (z : L) : Space b := E (FrameLabel.project e S (√k.θ • z.1))

def first (z : Ω) : Space b := E (cleanHigh y k G S z.1.1.1) + √(1-k.θ) • z.1.2

def high (z : Ω) : Space b := first y k G S E z + √D • z.2

def meanRead (z : Base y G S) :=
  (√(1+ξ/4))⁻¹ • tagMean y k G s (cleanTag y G S z.1) + z.2

def data (z : Ω) : T :=
  ((cleanSide y k G S z.1.1.1).1,high y k G S E D z,meanRead y k G s S ξ z.1.1)

theorem early_meas : Measurable (early y k G S E) :=
  E.continuous.measurable.comp ((FrameLabel.project e S).continuous_of_finiteDimensional.measurable.comp
    (measurable_fst.const_smul (√k.θ)))

theorem first_meas : Measurable (first y k G S E) :=
  (E.continuous.measurable.comp ((clean_high_meas y k G S).comp measurable_fst.fst.fst)).add
    (measurable_fst.snd.const_smul (√(1-k.θ)))

theorem high_meas : Measurable (high y k G S E D) :=
  (first_meas y k G S E).add (measurable_snd.const_smul (√D))

include h in
theorem mean_meas : Measurable (meanRead y k G s S ξ) :=
  (((tagMean_meas y k G s h).comp ((clean_tag_meas y G S).comp measurable_fst)).const_smul
    (√(1+ξ/4))⁻¹).add measurable_snd

include h in
theorem data_meas : Measurable (data y k G s S E D ξ) :=
  ((clean_side_meas y k G S).fst.comp measurable_fst.fst.fst).prodMk
    ((high_meas y k G S E D).prodMk ((mean_meas y k G s h S ξ).comp measurable_fst.fst))

theorem first_lp : MemLp (first y k G S E) 2 μ := by
  have hz : MemLp id 2 γ := IsGaussian.memLp_two_id
  have ha := (clean_high_lp y k G s h S).continuousLinearMap_comp
    E.toContinuousLinearEquiv.toContinuousLinearMap
  exact (((ha.comp_fst η).comp_fst γ).comp_fst γ).add
    (((hz.comp_snd ((ν).prod η)).comp_fst γ).const_smul (√(1-k.θ)))

end Six.OutputSecond.Canonical
