import Six.FineBlockDraw
import Six.FineBlockNoise

/-! Independent diagonal increments after a Gaussian observation.
The reference law on labels is left fixed by this processing. -/

noncomputable section

namespace Six.FineBlock

open MeasureTheory ProbabilityTheory InformationTheory Letters Letters.Channel
  Letters.Channel.GaussianInputs Letters.Entropy Letters.ShiftLaw Real Finset Six.Label
  FineInformation
open scoped ENNReal ProbabilityTheory

variable {α Ω κ : Type} [MeasurableSpace α] [MeasurableSpace Ω] [Fintype κ]
    {n : ℕ} (e : OrthonormalBasis κ ℝ (Space n))

def blur (J : Measure (Space n × α)) (ν : Measure (Space n)) :=
  (J.prod ν).map (fun z => (z.1.1 + z.2,z.1.2))

theorem info_blur (J : Measure (Space n × α)) [IsFiniteMeasure J]
    (ρ : Measure α) [IsProbabilityMeasure ρ] (ν : Measure (Space n))
    [IsProbabilityMeasure ν] :
    ListIndex.info (blur J ν) ρ ≤ ListIndex.info J ρ := by
  let T := fun z : (Space n × α) × Space n => (z.1.1 + z.2,z.1.2)
  have ht : Measurable T := (measurable_fst.fst.add measurable_snd).prodMk measurable_fst.snd
  have hsum : Measurable (fun z : Space n × Space n => z.1 + z.2) := by fun_prop
  have hm : (blur J ν).fst = (J.fst.prod ν).map (fun z => z.1 + z.2) := by
    have hh := Measure.map_prod_map J ν measurable_fst measurable_id
    rw [Measure.map_id] at hh
    rw [blur, Measure.fst, Measure.map_map measurable_fst ht, Measure.fst, hh,
      Measure.map_map hsum (measurable_fst.prodMap measurable_id)]
    rfl
  have he : ((J.fst.prod ρ).prod ν).map T = (blur J ν).fst.prod ρ := by
    rw [hm]
    have hperm : MeasurePreserving
        (fun z : (Space n × α) × Space n => ((z.1.1,z.2),z.1.2))
        ((J.fst.prod ρ).prod ν) ((J.fst.prod ν).prod ρ) :=
      (measurePreserving_prodAssoc J.fst ν ρ).symm.comp
        (((MeasurePreserving.id J.fst).prod Measure.measurePreserving_swap).comp
          (measurePreserving_prodAssoc J.fst ρ ν))
    exact (((hsum.measurePreserving (J.fst.prod ν)).prod (MeasurePreserving.id ρ)).comp hperm).map_eq
  have hi := klDiv_map_le (J.prod ν) ((J.fst.prod ρ).prod ν) ht
  rw [he] at hi
  refine hi.trans_eq ?_
  simpa only [Measure.compProd_const, ListIndex.info] using klDiv_compProd_left J (J.fst.prod ρ)
    (Kernel.const (Space n × α) ν)

theorem block_const (μ : Measure Ω) (X : Ω → Space n) (L : Ω → α) (t : ℝ) :
    block e μ X L (fun _ => t) = added μ X L t := by
  rw [block, gaussian_const, added]

theorem blur_block (μ : Measure Ω) [IsProbabilityMeasure μ] {X : Ω → Space n} {L : Ω → α}
    (hX : Measurable X) (hL : Measurable L) (S T : κ → ℝ)
    (hs : ∀ i, 0 ≤ S i) (ht : ∀ i, 0 ≤ T i) :
    blur (block e μ X L S) (HeatBlocks.gaussian e T) = block e μ X L (fun i => S i + T i) := by
  have hp := ((MeasurePreserving.id μ).prod (gaussian_add e S T hs ht)).comp
    (measurePreserving_prodAssoc μ (HeatBlocks.gaussian e S) (HeatBlocks.gaussian e T))
  have hm : Measurable (fun z : Ω × Space n => (X z.1 + z.2,L z.1)) := by fun_prop
  have hk : Measurable (fun z : (Space n × α) × Space n => (z.1.1 + z.2,z.1.2)) := by fun_prop
  have h := Measure.map_prod_map (μ.prod (HeatBlocks.gaussian e S)) (HeatBlocks.gaussian e T)
    hm measurable_id
  rw [Measure.map_id] at h
  rw [blur, block, block, h, Measure.map_map hk (hm.prodMap measurable_id),
    ← hp.map_eq, Measure.map_map hm hp.measurable]
  congr 1
  funext z
  exact Prod.ext (add_assoc _ _ _) rfl

theorem block_info_anti (μ : Measure Ω) [IsProbabilityMeasure μ] {X : Ω → Space n}
    {L : Ω → α} (hX : Measurable X) (hL : Measurable L)
    (ρ : Measure α) [IsProbabilityMeasure ρ] (S T : κ → ℝ)
    (hs : ∀ i, 0 ≤ S i) (ht : ∀ i, S i ≤ T i) :
    ListIndex.info (block e μ X L T) ρ ≤ ListIndex.info (block e μ X L S) ρ := by
  have hp : IsFiniteMeasure (block e μ X L S) := by unfold block; infer_instance
  have hi := info_blur (block e μ X L S) ρ (HeatBlocks.gaussian e (fun i => T i - S i))
  rw [blur_block e μ hX hL S _ hs (fun i => sub_nonneg.mpr (ht i))] at hi
  simpa only [add_sub_cancel] using hi

end Six.FineBlock
