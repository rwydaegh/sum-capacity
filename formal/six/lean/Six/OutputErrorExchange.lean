import Six.OutputErrorPrecision
import Letters.ScoreTest
import Letters.ChannelInfo

/-! # Exchanging two independent Gaussian readings

Whichever reading is conditioned on first, the entropy reduction
from the second one is the same conditional mutual information.
The side observation can be arbitrary.
-/

noncomputable section
namespace Six.OutputError.Gaussian

open Letters MeasureTheory ProbabilityTheory Real Smoothed
open scoped ENNReal ProbabilityTheory RealInnerProductSpace

variable {E F Ω Ξ B : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ] [MeasurableSpace B]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ν : Measure Ξ} [IsProbabilityMeasure ν]
    {L : Ω → B} {X : Ω → E} {Y : Ω → F}

local notation "γ" => stdGaussian E
local notation "η" => stdGaussian F

theorem given_extra (hL : Measurable L) (hx : Measurable X) :
    entropyGiven (μ.prod ν) (L ∘ Prod.fst) (X ∘ Prod.fst) = entropyGiven μ L X := by
  unfold entropyGiven conditional
  rw [← Measure.map_map hL measurable_fst,Measure.map_fst_prod,measure_univ,one_smul]
  refine integral_congr_ae ?_
  filter_upwards [condDistrib_fst_prod (μ := μ) hL.aemeasurable hx.aemeasurable ν] with b hb
  exact congrArg (fun m => entropy m id) hb

theorem info_pull {A : Type} [MeasurableSpace A] {U : Ω → A} {T : Ξ → Ω}
    (ht : MeasurePreserving T ν μ) (hL : Measurable L) (hu : Measurable U) (hx : Measurable X) :
    ScoreTest.conditionalInfo ν (U ∘ T) (X ∘ T) (L ∘ T) =
      ScoreTest.conditionalInfo μ U X L := by
  have he {C : Type} [MeasurableSpace C] {G : Ω → C} (hg : Measurable G) :
      ν.map (G ∘ T) = μ.map G := by rw [← Measure.map_map hg ht.measurable,ht.map_eq]
  have hc : condDistrib (X ∘ T) (L ∘ T) ν = condDistrib X L μ := by
    unfold condDistrib
    congr 1
    exact he (hL.prodMk hx)
  unfold ScoreTest.conditionalInfo
  rw [hc]
  exact congrArg₂ InformationTheory.klDiv (he ((hu.prodMk hL).prodMk hx))
    (congrArg (fun m => m ⊗ₘ (condDistrib X L μ).comap Prod.snd measurable_snd)
      (he (hu.prodMk hL)))

def paired (Y : Ω → F) (L : Ω → B) (z : Ω × F) := (Y z.1 + z.2,L z.1)

theorem one_order (hL : Measurable L) (hx : Measurable X) (hy : Measurable Y)
    (hi : MemLp X 2 μ) :
    (ScoreTest.conditionalInfo ((μ.prod η).prod γ)
      (fun z => Y z.1.1 + z.1.2) (fun z => X z.1.1 + z.2) (fun z => L z.1.1)).toReal =
      entropyGiven μ L X - entropyGiven (μ.prod η) (paired Y L) (X ∘ Prod.fst) := by
  have hm : Measurable (paired Y L) :=
    ((hy.comp measurable_fst).add measurable_snd).prodMk (hL.comp measurable_fst)
  have he := (Channel.information_eq hm (hx.comp measurable_fst)
    (hi.comp_fst η).norm.integrable_sq measurable_snd).2
  rw [← given_extra (ν := η) hL hx]
  exact he

set_option maxHeartbeats 500000 in
theorem exchange (hL : Measurable L) (hx : Measurable X) (hy : Measurable Y)
    (hi : MemLp X 2 μ) (hj : MemLp Y 2 μ) :
    entropyGiven μ L X - entropyGiven (μ.prod η) (paired Y L) (X ∘ Prod.fst) =
      entropyGiven μ L Y - entropyGiven (μ.prod γ) (paired X L) (Y ∘ Prod.fst) := by
  let T (z : (Ω × F) × E) := ((z.1.1,z.2),z.1.2)
  have hp : MeasurePreserving T ((μ.prod η).prod γ) ((μ.prod γ).prod η) :=
    (measurePreserving_prodAssoc μ γ η).symm.comp
      (((MeasurePreserving.id μ).prod Measure.measurePreserving_swap).comp
        (measurePreserving_prodAssoc μ η γ))
  rw [← one_order hL hx hy hi,← one_order hL hy hx hj,
    ScoreTest.conditionalInfo_comm (μ := (μ.prod η).prod γ)
      (S := fun z => Y z.1.1 + z.1.2) (T := fun z => X z.1.1 + z.2)
      (C := fun z => L z.1.1) ((hy.comp measurable_fst.fst).add measurable_fst.snd)
      ((hx.comp measurable_fst.fst).add measurable_snd) (hL.comp measurable_fst.fst)]
  have he := info_pull (L := fun z : (Ω × E) × F => L z.1.1)
    (U := fun z => X z.1.1+z.1.2) (X := fun z => Y z.1.1+z.2) hp
    (hL.comp measurable_fst.fst)
    ((hx.comp measurable_fst.fst).add measurable_fst.snd)
    ((hy.comp measurable_fst.fst).add measurable_snd)
  exact congrArg ENNReal.toReal he

end Six.OutputError.Gaussian
