import Six.HotTerminal

/-! # Finiteness of the terminal information
The low component has a finite second moment before the last Gaussian
increment. This alone bounds its information with the other readings.
-/

noncomputable section
namespace Six.HotDraw

open MeasureTheory ProbabilityTheory InformationTheory Letters.Channel GaussianInputs Real
  PilotCharge Comparison HotAugment HotDegrade CostLow
open scoped ENNReal ProbabilityTheory

variable {n m l : ℕ} (μ : Measure (Triple m n l)) [IsProbabilityMeasure μ]

theorem finite_info {a b c : ℝ} (hc : 0 < c)
    (hi : Integrable (fun z => ‖z.2‖^2) μ) :
    info (HotAugment.add μ a b c) ≠ ∞ := by
  let ρ := (normal m a).prod (normal n b)
  let Y (z : Triple m n l × Space m × Space n) := z.1.1 + z.2
  have hy : Measurable Y := measurable_fst.fst.add measurable_snd
  let Q := (μ.prod ρ).map Y
  let : IsProbabilityMeasure Q := (Measure.isProbabilityMeasure_map_iff hy.aemeasurable).mpr
    inferInstance
  have hh := HeatShift.coupled_normal (μ.prod ρ) Q hy (measurable_fst.snd) hc (hi.comp_fst ρ)
  have he : (((μ.prod ρ).prod (normal l c)).map
      (fun z => (Y z.1,z.1.1.2+z.2))) = HotAugment.add μ a b c := by
    rw [HotAugment.add, ν, ← Measure.prodAssoc_prod (μ := μ) (ν := ρ) (τ := normal l c),Measure.map_map
      (show Measurable (fun z : Triple m n l × Triple m n l => z.1+z.2) by fun_prop)
      MeasurableEquiv.prodAssoc.measurable]
    rfl
  have hf : (HotAugment.add μ a b c).fst = Q := by
    rw [← he,Measure.fst_map_prodMk (by fun_prop) (by fun_prop)]
    change ((μ.prod ρ).prod (normal l c)).map (Y ∘ Prod.fst) = Q
    rw [← Measure.map_map hy measurable_fst,← Measure.fst,Measure.fst_prod]
  rw [he,show (μ.prod ρ).map Y = Q from rfl,klDiv_self,zero_add,← hf] at hh
  have hd : divergence (HotAugment.add μ a b c) c ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hh
  rw [CostLow.split] at hd
  exact (ENNReal.add_ne_top.mp hd).2

variable (x : Word n) (k : Constants) (d : Design x) (s : Labels x k d)
    {v : Reference} {i j : Row} (h : Record x k d s v i j)
    (F : Space d.dimK ≃ᵐ Space m × Space l)

theorem low_moment (hF : MeasurePreserving F (normal d.dimK k.θ)
    ((normal m k.θ).prod (normal l k.θ))) (hAdd : ∀ z w, F (z+w) = F z + F w)
    (hθ : 0 < k.θ) :
    Integrable (fun z => ‖z.2‖^2) (means x k d s h F) := by
  have he : (means x k d s h F).snd =
      ((hotJoint x k d s h).map (triple x k d F)).snd := by
    rw [means,Measure.snd,Measure.snd, Measure.map_map measurable_snd (base_meas x k d s h F),
      Measure.map_map measurable_snd (triple_meas x k d F)]
    have hm := (pilot_meas x k d F).snd
    change (hotTags x k d s h).map _ =
      (hotJoint x k d s h).map ((fun z => (pilot x k d F z).2) ∘ Prod.fst)
    rw [← Measure.map_map hm measurable_fst, ← Measure.fst, hotJoint, Measure.fst_compProd]
    rfl
  have hs := hot_split x k d s h F hF hAdd hθ
  change (hotJoint x k d s h).map (triple x k d F) = _ at hs
  rw [hs] at he
  let L (i : x.I) := (F (d.pilot (x.X i))).2
  have hl := measurable_of_finite L
  have hm : Measurable (fun z : x.I × Space m × Space l =>
      (((F (d.pilot (x.X z.1))).1+z.2.1,d.part (x.X z.1)),L z.1+z.2.2)) :=
    (((measurable_of_finite (fun i => (F (d.pilot (x.X i))).1)).comp measurable_fst).add
      measurable_snd.fst |>.prodMk ((measurable_of_finite (fun i => d.part (x.X i))).comp
        measurable_fst)).prodMk ((hl.comp measurable_fst).add measurable_snd.snd)
  obtain ⟨C,hC⟩ := (Set.finite_range (fun i => ‖L i‖)).bddAbove
  have h₁ : MemLp L 2 x.p.dist :=
    MemLp.of_bound hl.aestronglyMeasurable C (ae_of_all _ fun i => hC (Set.mem_range_self i))
  have h₂ : MemLp (fun z : Space l => z) 2 (normal l k.θ) :=
    (memLp_two_iff_integrable_sq_norm measurable_id.aestronglyMeasurable).mpr (normal_energy _ _)
  have hh := (h₁.comp_fst ((normal m k.θ).prod (normal l k.θ))).add
    ((h₂.comp_snd (normal m k.θ)).comp_snd x.p.dist)
  have hnorm : Measurable (fun z : Space l => ‖z‖^2) := by fun_prop
  change Integrable ((fun z : Space l => ‖z‖^2) ∘ Prod.snd) _
  rw [← integrable_map_measure hnorm.aestronglyMeasurable measurable_snd.aemeasurable,
    ← Measure.snd,he,Measure.snd,Measure.map_map measurable_snd hm,
    integrable_map_measure hnorm.aestronglyMeasurable (measurable_snd.comp hm).aemeasurable]
  exact (memLp_two_iff_integrable_sq_norm hh.aestronglyMeasurable).mp hh

end Six.HotDraw
