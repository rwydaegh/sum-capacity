import Six.SyncJoinCosts
import Six.MeanDegradeHigh
import Six.MeanDegradeProcess

/-! The synchronized costs in the same coordinates as the pilot table.
The low reference is independent of the two stacked side coordinates. -/

noncomputable section
namespace Six.MeanDegrade

open MeasureTheory ProbabilityTheory InformationTheory Letters Letters.Channel GaussianInputs
  Real Comparison SyncJoin CostLow HotDraw
open scoped ENNReal

variable {m n l : ℕ}

theorem stack_noise (m n : ℕ) (H : ℝ) :
    MeasurePreserving (pack m n) ((normal m H).prod (normal n H)) (normal (m+n) H) := by
  refine ⟨(pack m n).measurable,?_⟩
  have he := pack_gaussian (fun _ : Fin m => H) (fun _ : Fin n => H)
  have hc : cat (fun _ : Fin m => H) (fun _ : Fin n => H) = fun _ => H := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp
  rw [hc,FineBlock.gaussian_const,FineBlock.gaussian_const,FineBlock.gaussian_const] at he
  exact he

def flatten (m n l : ℕ) : Triple m n l ≃ᵐ Space l × Space (m+n) :=
  MeasurableEquiv.prodComm.trans
    (MeasurableEquiv.prodCongr (MeasurableEquiv.refl _) (pack m n))

theorem flatten_ref (μ : Measure (Triple m n l)) [IsProbabilityMeasure μ] (q : ℝ) :
    (μ.fst.prod (normal l q)).map (flatten m n l) =
      (normal l q).prod (μ.map (flatten m n l)).snd := by
  have he : (μ.map (flatten m n l)).snd = μ.fst.map (pack m n) := by
    rw [Measure.snd,Measure.map_map measurable_snd (flatten m n l).measurable,
      Measure.fst,Measure.map_map (pack m n).measurable measurable_fst]
    rfl
  have hp := Measure.map_prod_map (normal l q) μ.fst measurable_id (pack m n).measurable
  rw [Measure.map_id] at hp
  rw [he,hp,← Measure.prod_swap,Measure.map_map
    (flatten m n l).measurable measurable_swap]
  rfl

variable {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : Ω → Triple m n l}

theorem flatten_law (hx : Measurable X) (H : ℝ) :
    (HotAugment.add (μ.map X) H H H).map (flatten m n l) =
      readings μ (fun z => (X z).2) (fun z => pack m n (X z).1)
        (normal l H) (normal (m+n) H) := by
  have hg : MeasurePreserving (flatten m n l) (HotAugment.ν H H H)
      ((normal l H).prod (normal (m+n) H)) :=
    ((MeasurePreserving.id _).prod (stack_noise m n H)).comp Measure.measurePreserving_swap
  have hp := (MeasurePreserving.id μ).prod hg
  have hm := (pack m n).measurable.comp hx.fst
  have ha : Measurable (fun z : Triple m n l × Triple m n l => z.1+z.2) := by fun_prop
  erw [HotAugment.add,NoisyDisclosure.append_map μ _ hx ha,
    Measure.map_map (flatten m n l).measurable ((hx.comp measurable_fst).add measurable_snd),
    readings, ← hp.map_eq, Measure.map_map (read_meas hx.snd hm) hp.measurable]
  congr 1
  funext z
  exact Prod.ext rfl (stack_add (X z.1).1.1 z.2.1.1 (X z.1).1.2 z.2.1.2)

theorem cost_eq (hx : Measurable X) (p H : ℝ) :
    2 * (divergence (HotAugment.add (μ.map X) H H H) (p+H)).toReal =
      SyncJoin.hot μ (fun z => (X z).2) (fun z => pack m n (X z).1) p H := by
  let : IsProbabilityMeasure (μ.map X) :=
    (Measure.isProbabilityMeasure_map_iff hx.aemeasurable).mpr inferInstance
  rw [divergence, Channel.kl_rearrange _ _ (flatten m n l),flatten_ref,flatten_law μ hx]
  rfl

variable (ν : Measure (Space n)) [IsProbabilityMeasure ν] (b : Heats)

omit [IsProbabilityMeasure ν] in
theorem marginal_eq :
    highLoss ν b = SyncJoin.marginal (highWord ν b) id 1 1.6 := by
  rw [highLoss, heat_eq, SyncJoin.marginal, show (1:ℝ)+1.6 = 2.6 by norm_num]
  simp only [one_smul]
  rfl

theorem high_lp (hi : Integrable (fun z => ‖z‖^2) ν) :
    MemLp id 2 (highWord ν b) := by
  rw [memLp_two_iff_integrable_sq_norm measurable_id.aestronglyMeasurable, highWord,
    integrable_map_measure (by fun_prop) (by fun_prop)]
  exact AngleGeometry.scaled_integrable (AngleGeometry.heat_energy hi _ (d_pos b).le).1 _

end Six.MeanDegrade
