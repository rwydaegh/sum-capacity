import Six.LowShift
import Six.LowDisintegrate

/-!
# Disclosing a noisy vector along with the pilot

The comparison uses a fixed reference for the residual. Keep the
actual distribution of the tag, but give the new reading zero signal
in the reference experiment. The chain rule removes the discrepancy
between the actual and reference laws of the enlarged tag.
-/

noncomputable section
namespace Six.HighExtras

open MeasureTheory ProbabilityTheory InformationTheory Letters.Channel GaussianInputs
open scoped ENNReal

variable {Ω A E : Type} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace E]
    [StandardBorelSpace E] [Nonempty E]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (γ : Measure E) [IsProbabilityMeasure γ]
    {n : ℕ} {S : Ω → A} {X : Ω → Space n} {V : Ω → E} {t : ℝ}

def loss (S : Ω → A) (V : Ω → E) :=
  klDiv (μ.map (fun ω => (S ω,V ω))) ((μ.map S).prod γ)

omit [StandardBorelSpace E] [Nonempty E] [IsProbabilityMeasure μ] [IsProbabilityMeasure γ] in
theorem loss_eq (hs : Measurable S) (hv : Measurable V) :
    loss μ γ S V = klDiv (μ.map (fun ω => (S ω,V ω)))
      ((μ.map (fun ω => (S ω,V ω))).fst.prod γ) := by
  rw [loss,Measure.fst_map_prodMk hs hv]

theorem disclose (hs : Measurable S) (hv : Measurable V) (hx : Measurable X)
    (ht : 0 < t) (hi : Integrable (fun ω => ‖X ω‖^2) μ) :
    loss (μ.prod (normal n t)) γ (fun z => (S z.1,X z.1+z.2)) (V ∘ Prod.fst) ≤
      loss μ γ S V + ENNReal.ofReal ((∫ ω, ‖X ω‖^2 ∂μ)/(2*t)) := by
  let Q := μ.map S
  let ν := normal n t
  let ρ := (μ.prod ν).map (fun z => ((S z.1,X z.1+z.2),V z.1))
  let F (z : (A × E) × Space n) := ((z.1.1,z.2),z.1.2)
  have hm : Measurable F := (measurable_fst.fst.prodMk measurable_snd).prodMk measurable_fst.snd
  let : IsProbabilityMeasure Q :=
    (Measure.isProbabilityMeasure_map_iff hs.aemeasurable).mpr inferInstance
  let : IsProbabilityMeasure ρ :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  have hp : MeasurePreserving F ((Q.prod γ).prod ν) ((Q.prod ν).prod γ) :=
    ((measurePreserving_prodAssoc Q ν γ).symm MeasurableEquiv.prodAssoc).comp
      (((MeasurePreserving.id Q).prod Measure.measurePreserving_swap).comp
        (measurePreserving_prodAssoc Q γ ν))
  have he := (klDiv_map_le _ _ hm).trans
    (HeatShift.coupled_normal μ (Q.prod γ) (hs.prodMk hv) hx ht hi)
  rw [hp.map_eq, Measure.map_map hm (by fun_prop)] at he
  rw [loss_eq (μ.prod (normal n t)) γ (by fun_prop) (hv.comp measurable_fst)]
  change klDiv ρ (ρ.fst.prod γ) ≤ _
  rw [← LowDisintegrate.conditionalKL_eq]
  refine le_trans (b := klDiv ρ ((Q.prod ν).prod γ)) ?_ he
  rw [LowDisintegrate.chain]
  exact le_add_self

end Six.HighExtras
