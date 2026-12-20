import Six.HotFinite
import Six.HotMarginal
import Six.AngleGeometry

/-! Conditional Gaussian divergence after further observation noise.
The side coordinates may be rescaled before adding noise. -/

noncomputable section
namespace Six.MeanDegrade

open MeasureTheory ProbabilityTheory InformationTheory Letters Letters.Channel
  GaussianInputs Concatenation CostLow HotDraw AngleGeometry
open scoped ENNReal

variable {α β γ : Type} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    {l m n : ℕ}

theorem process (μ : Measure (α × Space l)) [IsProbabilityMeasure μ]
    (ρ : Measure β) [IsProbabilityMeasure ρ] {g : α × β → γ} (hg : Measurable g)
    {q t : ℝ} (hq : 0 ≤ q) (ht : 0 ≤ t) :
    divergence ((μ.prod (ρ.prod (normal l t))).map
      (fun z => (g (z.1.1,z.2.1),z.1.2 + z.2.2))) (q+t) ≤ divergence μ q := by
  let f (z : (α × Space l) × β × Space l) := (g (z.1.1,z.2.1),z.1.2 + z.2.2)
  have hf : Measurable f :=
    (hg.comp (measurable_fst.fst.prodMk measurable_snd.fst)).prodMk
      (measurable_fst.snd.add measurable_snd.snd)
  have he : (μ.prod (ρ.prod (normal l t)) |>.map f).fst = (μ.fst.prod ρ).map g := by
    have hh := Measure.map_prod_map μ (ρ.prod (normal l t)) measurable_fst measurable_fst
    rw [← Measure.fst, ← Measure.fst, Measure.fst_prod] at hh
    rw [Measure.fst, Measure.map_map measurable_fst hf, hh,
      Measure.map_map hg (measurable_fst.prodMap measurable_fst)]
    rfl
  have hp : MeasurePreserving f ((μ.fst.prod (normal l q)).prod (ρ.prod (normal l t)))
      (((μ.fst.prod ρ).map g).prod (normal l (q+t))) :=
    ((hg.measurePreserving _).prod (HotAugment.normal_add l hq ht)).comp
      (regroup_law μ.fst (normal l q) ρ (normal l t))
  change divergence ((μ.prod (ρ.prod (normal l t))).map f) (q+t) ≤ _
  rw [divergence, he, ← hp.map_eq]
  refine (klDiv_map_le _ _ hf).trans_eq ?_
  simpa only [Measure.compProd_const, divergence] using klDiv_compProd_left μ
    (μ.fst.prod (normal l q)) (Kernel.const (α × Space l) (ρ.prod (normal l t)))

/-- The measured loss is a real number. Only the signal in the low
block needs a second moment, even when the label is continuous. -/
theorem finite (μ : Measure (Triple m n l)) [IsProbabilityMeasure μ]
    (hi : Integrable (fun z => ‖z.2‖^2) μ) {a b c q : ℝ} (hc : 0 < c) (hq : 0 < q) :
    divergence (HotAugment.add μ a b c) q ≠ ∞ := by
  rw [CostLow.split]
  refine ENNReal.add_ne_top.mpr ⟨?_, finite_info μ hc hi⟩
  have h : Integrable (fun z => ‖z‖^2) μ.snd := by
    rw [Measure.snd, integrable_map_measure (by fun_prop) measurable_snd.aemeasurable]
    exact hi
  have he : (HotAugment.add μ a b c).snd = heat μ.snd 1 c := by
    have hp := Measure.map_prod_map μ.snd (stdGaussian (Space l)) measurable_id
      (show Measurable (fun z : Space l => Real.sqrt c • z) by fun_prop)
    rw [Measure.map_id] at hp
    rw [marginal, normal, hp, Measure.map_map (show Measurable (fun z : Space l × Space l => z.1 + z.2) by fun_prop)
      (measurable_id.prodMap (show Measurable (fun z : Space l => Real.sqrt c • z) by fun_prop))]
    simp only [heat, one_smul]
    rfl
  have hr : normal l q = GaussianList.gaussian (Space l) q :=
    (GaussianList.gaussian_eq_map _ hq).symm
  rw [he, hr, kl_heat _ _ hc hq]
  exact (kl_unit h _ (div_pos hq hc)).1

end Six.MeanDegrade
