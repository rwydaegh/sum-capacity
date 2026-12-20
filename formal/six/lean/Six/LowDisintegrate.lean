import Six.FineBlockDisintegrate
import Six.TransportPartner

/-!
# Conditional divergence for the low observation

Keep the first coordinate as an arbitrary side observation. The cost
of coupling the second coordinate to an independent reference uses
only the part of the joint divergence left after the first marginal.
-/

noncomputable section
namespace Six.LowDisintegrate

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal ProbabilityTheory

variable {U E : Type} [MeasurableSpace U] [MeasurableSpace E]
    [StandardBorelSpace E] [Nonempty E]

section Observed

variable {Ω : Type} [MeasurableSpace Ω] (ρ : Measure Ω) [IsProbabilityMeasure ρ]
    (π : Measure U) (γ : Measure E) [IsProbabilityMeasure π] [IsProbabilityMeasure γ]
    {L : Ω → U} {Y : Ω → E}

/-- The conditioning variable and the transported observation can
be functions on the original experiment. -/
theorem observed_chain (hL : Measurable L) (hY : Measurable Y) :
    klDiv (ρ.map (fun ω => (L ω, Y ω))) (π.prod γ) =
      klDiv (ρ.map L) π + ∫⁻ y, klDiv (condDistrib Y L ρ y) γ ∂ρ.map L := by
  let : IsProbabilityMeasure (ρ.map L) :=
    (Measure.isProbabilityMeasure_map_iff hL.aemeasurable).mpr inferInstance
  rw [← compProd_map_condDistrib hL.aemeasurable hY.aemeasurable,
    ← Measure.compProd_const, klDiv_compProd_eq_add, FineBlock.conditional_kl]
  rfl

end Observed

variable (μ : Measure (U × E)) [IsProbabilityMeasure μ]
    (π : Measure U) (γ : Measure E) [IsProbabilityMeasure π] [IsProbabilityMeasure γ]

def conditionalKL := ∫⁻ y, klDiv (condDistrib Prod.snd Prod.fst μ y) γ ∂μ.fst

theorem chain : klDiv μ (π.prod γ) = klDiv μ.fst π + conditionalKL μ γ := by
  have he := observed_chain μ π γ measurable_fst measurable_snd
  rw [show (fun z : U × E => (z.1,z.2)) = id from rfl, Measure.map_id] at he
  exact he

theorem conditionalKL_eq : conditionalKL μ γ = klDiv μ (μ.fst.prod γ) := by
  rw [chain, klDiv_self, zero_add]

theorem finite (h : klDiv μ (π.prod γ) ≠ ∞) :
    klDiv μ.fst π ≠ ∞ ∧ conditionalKL μ γ ≠ ∞ := by
  rwa [chain, ENNReal.add_ne_top] at h

theorem conditionalKL_sub (h : klDiv μ (π.prod γ) ≠ ∞) :
    conditionalKL μ γ = klDiv μ (π.prod γ) - klDiv μ.fst π := by
  rw [chain, ENNReal.add_sub_cancel_left (finite μ π γ h).1]

theorem doubled (h : klDiv μ (π.prod γ) ≠ ∞) :
    2 * (conditionalKL μ γ).toReal =
      2 * (klDiv μ (π.prod γ)).toReal - 2 * (klDiv μ.fst π).toReal := by
  obtain ⟨hl, hr⟩ := finite μ π γ h
  rw [chain, ENNReal.toReal_add hl hr]
  ring

theorem measurable_fiber :
    Measurable (fun y => klDiv (condDistrib Prod.snd Prod.fst μ y) γ) :=
  FineBlock.measurable_kl (condDistrib Prod.snd Prod.fst μ) (Kernel.const U γ)

theorem finite_ae (h : klDiv μ (π.prod γ) ≠ ∞) :
    ∀ᵐ y ∂μ.fst, klDiv (condDistrib Prod.snd Prod.fst μ y) γ < ∞ :=
  ae_lt_top (measurable_fiber μ γ) (finite μ π γ h).2

theorem integrable_fiber (h : klDiv μ (π.prod γ) ≠ ∞) :
    Integrable (fun y => (klDiv (condDistrib Prod.snd Prod.fst μ y) γ).toReal) μ.fst :=
  integrable_toReal_of_lintegral_ne_top (measurable_fiber μ γ).aemeasurable (finite μ π γ h).2

theorem doubled_integral (h : klDiv μ (π.prod γ) ≠ ∞) :
    (∫ y, 2 * (klDiv (condDistrib Prod.snd Prod.fst μ y) γ).toReal ∂μ.fst) =
      2 * (klDiv μ (π.prod γ)).toReal - 2 * (klDiv μ.fst π).toReal := by
  rw [integral_const_mul, integral_toReal (measurable_fiber μ γ).aemeasurable (finite_ae μ π γ h)]
  exact doubled μ π γ h

theorem observed_eq {Ω : Type} [MeasurableSpace Ω] (ρ : Measure Ω) [IsProbabilityMeasure ρ]
    {L : Ω → U} {Y : Ω → E} (hL : Measurable L) (hY : Measurable Y)
    (hj : ρ.map (fun ω => (L ω, Y ω)) = μ) :
    (∫⁻ y, klDiv (condDistrib Y L ρ y) γ ∂ρ.map L) = conditionalKL μ γ := by
  have he := observed_chain ρ μ.fst γ hL hY
  have hl := congrArg Measure.fst hj
  rw [Measure.fst_map_prodMk hL hY] at hl
  rw [hj, hl, klDiv_self, zero_add] at he
  rw [hl, ← he, conditionalKL_eq]

end Six.LowDisintegrate
