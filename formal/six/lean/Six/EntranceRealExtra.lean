import Six.EntranceRealPosterior
import Six.EntranceRealRelease

/-! A single pair of new noisy readings defines one posterior for all
heats. The joint Gaussian noise of the residual may be sampled before
or after the new readings. This permits charging the observed energies
directly on the original experiment. -/

noncomputable section
namespace Six.EntranceReal

open MeasureTheory ProbabilityTheory HeatBlocks Letters Letters.Entropy
  Letters.Channel Comparison Comparison.TwoRows HighExtras GaussianInputs
open scoped ENNReal ProbabilityTheory

private theorem exchange {A B C : Type} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    (μ : Measure A) (ν : Measure B) (ρ : Measure C)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ] :
    MeasurePreserving (fun z : (A × B) × C => ((z.1.1,z.2),z.1.2))
      ((μ.prod ν).prod ρ) ((μ.prod ρ).prod ν) :=
  ((measurePreserving_prodAssoc μ ρ ν).symm MeasurableEquiv.prodAssoc).comp
    (((MeasurePreserving.id μ).prod Measure.measurePreserving_swap).comp
      (measurePreserving_prodAssoc μ ν ρ))

namespace Classes

variable {ι κ Ω W : Type} [Fintype ι] [Fintype κ]
    [MeasurableSpace Ω] {n l m : ℕ} (a : Classes ι κ (Space n) Ω)
    [MeasurableSpace ι] [MeasurableSingletonClass ι] [MeasurableSpace W]
    (μ : Measure W) [IsProbabilityMeasure μ] {L : W → Ω} {I : W → ι}
    {X : W → Space l} {Y : W → Space m} {θ : ℝ}

local notation "γ" => stdGaussian (Space n)

omit [MeasurableSingletonClass ι] [IsProbabilityMeasure μ] in
theorem Tagged.first (ha : a.Tagged μ L I) : MeasurePreserving L μ a.μ := by
  let := a.prob
  have hh : MeasurePreserving Prod.fst (a.μ ⊗ₘ a.posterior) a.μ :=
    ⟨measurable_fst,Measure.fst_compProd _ _⟩
  exact hh.comp ha

theorem enrich [StandardBorelSpace ι] [Nonempty ι]
    (ha : a.Tagged μ L I) (hx : Measurable X) (hy : Measurable Y) (θ : ℝ) :
    ∃ (ν : Measure ((Ω × Space l) × Space m)) (_ : IsProbabilityMeasure ν)
      (hR : MeasurePreserving (fun z : (Ω × Space l) × Space m => z.1.1) ν a.μ) (p : ((Ω × Space l) × Space m) → Law ι)
      (hp : Measurable (fun z => (p z).prob)),
      (a.refine p hR hp).Tagged (HighExtras.pair μ l m θ) (tag L X Y) (fun z => I z.1.1) := by
  have hL := Tagged.first a μ ha
  have hi : Measurable I := (show MeasurePreserving (fun w => (L w,I w)) μ _ from ha).measurable.snd
  have ht : Measurable (tag L X Y) := by have := hL.measurable; unfold tag; fun_prop
  have hj : Measurable (fun z : (W × Space l) × Space m => I z.1.1) := hi.comp measurable_fst.fst
  have hh : MeasurePreserving ((fun z : (Ω × Space l) × Space m => z.1.1) ∘ tag L X Y) (HighExtras.pair μ l m θ) a.μ :=
    hL.comp (measurePreserving_fst.comp measurePreserving_fst)
  let ν := (HighExtras.pair μ l m θ).map (tag L X Y)
  let : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff ht.aemeasurable).mpr inferInstance
  obtain ⟨p,hp,he⟩ := a.posterior_exists _ ht measurable_fst.fst hh hj
  exact ⟨ν,inferInstance,a.label_map _ ht measurable_fst.fst hh,p,hp,ht.prodMk hj,he.symm⟩

variable {ν : Measure ((Ω × Space l) × Space m)} [IsProbabilityMeasure ν]
    (hR : MeasurePreserving (fun z : (Ω × Space l) × Space m => z.1.1) ν a.μ)
    (p : ((Ω × Space l) × Space m) → Law ι)
    (hp : Measurable (fun z => (p z).prob)) (Q T : κ → ℝ)
    {k : Constants} {f : Frame} {j : Row}

local notation "c" => a.refine p hR hp

def augmented : Refinement a ((Ω × Space l) × Space m) :=
  ⟨ν,inferInstance,fun z => z.1.1,hR,p,hp⟩

def heatedWord (L : W → Ω) (I : W → ι) (z : W × Space n) :=
  a.X (L z.1) (I z.1) + rootMap a.e T z.2

set_option maxHeartbeats 500000 in
omit [IsProbabilityMeasure μ] in
theorem heatedWord_meas (ha : a.Tagged μ L I) :
    Measurable (a.heatedWord T L I) := by
  have hh : Measurable (fun z => (L z,I z)) :=
    (show MeasurePreserving (fun w => (L w,I w)) μ _ from ha).measurable
  have hm : Measurable (fun w => ∑ j, (a.q w).prob j • a.x j) :=
    Finset.measurable_fun_sum _ fun j _ => ((measurable_pi_apply j).comp a.hq).smul measurable_const
  have hv : Measurable (fun z => a.X (L z) (I z)) :=
    ((measurable_of_finite a.x).comp hh.snd).sub (hm.comp hh.fst)
  exact (hv.comp measurable_fst).add ((rootMap a.e T).continuous.measurable.comp measurable_snd)

private theorem after (hn : (c).Tagged (HighExtras.pair μ l m θ) (tag L X Y)
    (fun z => I z.1.1)) :
    (c).Represents T (HighExtras.pair (μ.prod γ) l m θ)
      (tag (L ∘ Prod.fst) (X ∘ Prod.fst) (Y ∘ Prod.fst))
      (fun z => a.heatedWord T L I z.1.1) := by
  let A := HighExtras.pair μ l m θ
  let B := HighExtras.pair (μ.prod γ) l m θ
  let swap (z : ((W × Space n) × Space l) × Space m) :=
    (((z.1.1.1,z.1.2),z.2),z.1.1.2)
  have hswap : MeasurePreserving swap B (A.prod γ) :=
    (exchange (μ.prod (normal l θ)) γ (normal m 1)).comp
      ((exchange μ γ (normal l θ)).prod (MeasurePreserving.id (normal m 1)))
  obtain ⟨e,he⟩ := Tagged.represents (c) A hn T
  have hh := Tagged.draw (c) A hn
  have hpres := ((c).sample_law T).comp hh
  refine ⟨e,he.trans ?_⟩
  erw [← hswap.map_eq,Measure.map_map hpres.measurable hswap.measurable]
  rfl

set_option maxHeartbeats 500000 in
def release
    (ha : a.Tagged μ L I) (hx : Measurable X) (hy : Measurable Y)
    (hn : (c).Tagged (HighExtras.pair μ l m k.θ) (tag L X Y) (fun z => I z.1.1))
    (hi : Integrable (fun ω => ‖X ω‖^2) μ)
    (hj : Integrable (fun ω => ‖Y ω‖^2) μ)
    (h₁ : (∫ ω, ‖X ω‖^2 ∂μ) ≤ j.eB)
    (h₂ : (∫ ω, ‖Y ω‖^2 ∂μ) ≤ 2*k.θ*f.B + 2*j.eB) :
    (a.augmented hR p hp).Release T k f j := by
  let V := a.heatedWord T L I
  have hl := (Tagged.first a μ ha).measurable
  have hv := a.heatedWord_meas μ T ha
  have hf : MeasurePreserving Prod.fst (μ.prod γ) μ := measurePreserving_fst
  have he₁ : (∫ z, ‖(X ∘ Prod.fst) z‖^2 ∂μ.prod γ) ≤ j.eB :=
    (hf.hasLaw.integral_comp hi.aestronglyMeasurable).trans_le h₁
  have he₂ : (∫ z, ‖(Y ∘ Prod.fst) z‖^2 ∂μ.prod γ) ≤ 2*k.θ*f.B+2*j.eB :=
    (hf.hasLaw.integral_comp hj.aestronglyMeasurable).trans_le h₂
  refine ⟨W × Space n, inferInstance, μ.prod γ, inferInstance, L ∘ Prod.fst, V,
    hl.comp measurable_fst, hv, l, m, X ∘ Prod.fst, Y ∘ Prod.fst,
    hx.comp measurable_fst, hy.comp measurable_fst, hi.comp_fst _, hj.comp_fst _,
    he₁,he₂,Tagged.represents a μ ha T,?_⟩
  exact a.after μ hR p hp T hn

end Classes
end Six.EntranceReal
