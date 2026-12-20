import Six.MeanDegradeReference
import Six.FineBlockDegrade

/-! Add Gaussian noise in the pilot coordinates, leaving the other
readings unchanged. Then replace their diagonal pilot reference with a
scalar one. The two operations account for distinct terms of the bound. -/

noncomputable section
namespace Six.MeanDegrade

open MeasureTheory ProbabilityTheory InformationTheory Letters Letters.Channel
  HeatBlocks Real Finset FineBlock
open scoped ENNReal RealInnerProductSpace

variable {α κ : Type} [MeasurableSpace α] [Fintype κ] {n : ℕ}
    (e : OrthonormalBasis κ ℝ (Space n)) (μ : Measure (Space n × α))
    [IsProbabilityMeasure μ] (ρ : Measure α) [IsProbabilityMeasure ρ]
    (B S C : κ → ℝ)

def heated := blur μ (HeatBlocks.gaussian e S)

instance heated_probability : IsProbabilityMeasure (heated e μ S) :=
  (Measure.isProbabilityMeasure_map_iff
    (show Measurable (fun z : (Space n × α) × Space n => (z.1.1 + z.2,z.1.2))
      by fun_prop).aemeasurable).mpr inferInstance

theorem heat_drop (hB : ∀ i, 0 ≤ B i) (hS : ∀ i, 0 ≤ S i) :
    klDiv (heated e μ S) ((HeatBlocks.gaussian e (fun i => B i + S i)).prod ρ) ≤
      klDiv μ ((HeatBlocks.gaussian e B).prod ρ) := by
  let G := HeatBlocks.gaussian e B
  let N := HeatBlocks.gaussian e S
  let T (z : (Space n × α) × Space n) := (z.1.1 + z.2,z.1.2)
  have ht : Measurable T := (measurable_fst.fst.add measurable_snd).prodMk measurable_fst.snd
  have hp : MeasurePreserving
      (fun z : (Space n × α) × Space n => ((z.1.1,z.2),z.1.2))
      ((G.prod ρ).prod N) ((G.prod N).prod ρ) :=
    (measurePreserving_prodAssoc G N ρ).symm.comp
      (((MeasurePreserving.id G).prod Measure.measurePreserving_swap).comp
        (measurePreserving_prodAssoc G ρ N))
  have hg : MeasurePreserving T ((G.prod ρ).prod N)
      ((HeatBlocks.gaussian e (fun i => B i + S i)).prod ρ) :=
    ((gaussian_add e B S hB hS).prod (MeasurePreserving.id ρ)).comp hp
  rw [← hg.map_eq]
  refine (klDiv_map_le (μ.prod N) ((G.prod ρ).prod N) ht).trans_eq ?_
  simpa only [Measure.compProd_const] using klDiv_compProd_left μ (G.prod ρ)
    (Kernel.const (Space n × α) N)

variable [StandardBorelSpace α] [Nonempty α]

theorem reference_joint (hB : ∀ i, 0 < B i) (hC : ∀ i, 0 < C i)
    (hi : ∀ i, Integrable (fun z => ⟪e i,z⟫^2) μ.fst)
    (hf : klDiv μ ((HeatBlocks.gaussian e B).prod ρ) ≠ ∞) :
    klDiv μ ((HeatBlocks.gaussian e C).prod ρ) ≠ ∞ ∧
    2 * (klDiv μ ((HeatBlocks.gaussian e C).prod ρ)).toReal -
      2 * (klDiv μ ((HeatBlocks.gaussian e B).prod ρ)).toReal =
        price e μ.fst C - price e μ.fst B := by
  rw [ListIndex.chain] at hf
  obtain ⟨hl,hr⟩ := ENNReal.add_ne_top.mp hf
  obtain ⟨hc,he⟩ := reference_change e μ.fst B C hB hC hi hl
  rw [ListIndex.chain,ListIndex.chain μ (HeatBlocks.gaussian e B) ρ,
    ENNReal.toReal_add hc hr,ENNReal.toReal_add hl hr]
  exact ⟨ENNReal.add_ne_top.mpr ⟨hc,hr⟩,by linear_combination he⟩

/-- The entropy of the high block is unchanged by heating the pilot. -/
theorem heat_reference (hB : ∀ i, 0 < B i) (hS : ∀ i, 0 ≤ S i) (hC : ∀ i, 0 < C i)
    (hi : ∀ i, Integrable (fun z => ⟪e i,z⟫^2) (heated e μ S).fst)
    (hf : klDiv μ ((HeatBlocks.gaussian e B).prod ρ) ≠ ∞) (H : ℝ) :
    H - 2 * (klDiv μ ((HeatBlocks.gaussian e B).prod ρ)).toReal ≤
      H - 2 * (klDiv (heated e μ S) ((HeatBlocks.gaussian e C).prod ρ)).toReal +
        (price e (heated e μ S).fst C -
          price e (heated e μ S).fst (fun i => B i + S i)) := by
  have hh := heat_drop e μ ρ B S (fun i => (hB i).le) hS
  have he := (reference_joint e (heated e μ S) ρ _ C
    (fun i => add_pos_of_pos_of_nonneg (hB i) (hS i)) hC hi (ne_top_of_le_ne_top hf hh)).2
  linarith only [he,ENNReal.toReal_mono hf hh]

end Six.MeanDegrade
