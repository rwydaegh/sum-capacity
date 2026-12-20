import Six.OutputErrorRefinement
import Six.OutputErrorMeasurable

/-! # Averaging the entropy after the clean reading

The posterior of the hidden data may vary with the pilot observation.
A single disintegration of the joint reading and signal supplies the
conditional distributions in each pilot fiber and on the whole sample.
-/

noncomputable section
namespace Six.OutputError.Gaussian

open Letters Letters.Channel MeasureTheory ProbabilityTheory Smoothed Real
open scoped ENNReal ProbabilityTheory RealInnerProductSpace

variable {α β Ω : Type} [MeasurableSpace α] [StandardBorelSpace α] [MeasurableSpace β] [MeasurableSpace Ω]
    {n : ℕ} (ν : Measure β) [IsProbabilityMeasure ν] (K : Kernel β Ω) [IsMarkovKernel K]
    {L : Ω → α} {X : Ω → Space n}

local notation "μ" => ν ⊗ₘ K
local notation "Z" => (fun z : β × Ω => (Prod.fst z,L (Prod.snd z)))
local notation "Y" => (X ∘ (@Prod.snd β Ω))

set_option maxHeartbeats 600000 in
theorem average_given (hl : Measurable L) (hx : Measurable X) (hi : MemLp Y 2 μ) :
    Integrable (fun y => entropyGiven (K y) L X) ν ∧
    (∫ y, entropyGiven (K y) L X ∂ν) = entropyGiven μ Z Y := by
  let J := K.map (fun z => (L z,X z))
  have hJ : IsMarkovKernel J := Kernel.IsMarkovKernel.map _ (hl.prodMk hx)
  let C := J.condKernel
  let F (z) := entropy (C z) id
  have hf : Measurable F := measurable_entropy C measurable_id
  have hz : Measurable Z := measurable_fst.prodMk (hl.comp measurable_snd)
  have hy : Measurable Y := hx.comp measurable_snd
  have hj : (μ).map (fun z => (Z z,Y z)) = (ν ⊗ₘ J.fst) ⊗ₘ C := by
    rw [← Measure.compProd_assoc,J.disintegrate J.condKernel]
    unfold J
    rw [Measure.compProd_map (hl.prodMk hx),
      Measure.map_map (by fun_prop) (measurable_id.prodMap (hl.prodMk hx))]
    rfl
  have hm := congrArg Measure.fst hj
  rw [Measure.fst_map_prodMk hz hy,Measure.fst_compProd] at hm
  have he : condDistrib Y Z μ =ᵐ[(μ).map Z] C := by
    apply condDistrib_ae_eq_of_measure_eq_compProd_of_measurable hz hy
    rw [hm,hj]
  have hF : (fun y => entropy (condDistrib Y Z μ y) id) =ᵐ[(μ).map Z] F := by
    filter_upwards [he] with z h
    exact congrArg (fun ρ => entropy ρ id) h
  have := (Measure.isProbabilityMeasure_map_iff hz.aemeasurable).mpr
    (inferInstance : IsProbabilityMeasure μ)
  have hu : Integrable (fun y : Space n => ‖id y‖^2) (condDistrib Y Z μ ∘ₘ (μ).map Z) := by
    rw [condDistrib_comp_map hz.aemeasurable hy.aemeasurable]
    exact (integrable_map_measure (by fun_prop) hy.aemeasurable).mpr hi.norm.integrable_sq
  have hI : Integrable F (ν ⊗ₘ J.fst) := by
    rw [← hm]
    exact (conditional_integrable measurable_id hu).congr hF
  have hL (y) : J.fst y = (K y).map L := by
    rw [Kernel.fst_apply,show J y = _ from Kernel.map_apply K (hl.prodMk hx) y,
      Measure.map_map measurable_fst (hl.prodMk hx)]
    rfl
  have hE (y) : entropyGiven (K y) L X = ∫ l, F (y,l) ∂J.fst y := by
    have hc := Kernel.condKernel_apply_eq_condKernel J y
    have hk : (J y).condKernel = condDistrib X L (K y) := by
      unfold condDistrib
      congr 1
      exact Kernel.map_apply K (hl.prodMk hx) y
    rw [hL,hk] at hc
    rw [hL]
    refine integral_congr_ae ?_
    filter_upwards [hc] with z h
    exact congrArg (fun ρ => entropy ρ id) h.symm
  simp_rw [hE]
  constructor
  · have hh := ((Measure.integrable_compProd_iff hI.aestronglyMeasurable).mp hI).2
    exact hh.mono' (hf.stronglyMeasurable.integral_kernel_prod_right').aestronglyMeasurable
      (ae_of_all _ fun _ => norm_integral_le_integral_norm _)
  · rw [← Measure.integral_compProd hI,← hm]
    exact integral_congr_ae hF.symm

end Six.OutputError.Gaussian
