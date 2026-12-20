import Six.FineBlockDraw

/-! A diagonal Gaussian observation is equivalent to an ordinary
unit-noise reading of the input in whitened coordinates. -/

noncomputable section

namespace Six.FineBlock

open MeasureTheory ProbabilityTheory InformationTheory Letters Letters.Channel
  Letters.Channel.GaussianInputs Letters.Entropy Letters.ShiftLaw Real Finset Six.Label
  FineInformation HeatBlocks
open scoped ENNReal ProbabilityTheory

variable {α κ Ω : Type} [Fintype κ] {n : ℕ} (e : OrthonormalBasis κ ℝ (Space n))

def whiten (x : Word n) (T : κ → ℝ) : Word n where
  I := x.I
  space := x.space
  singleton := x.singleton
  p := x.p
  X i := inverseRoot e T (x.X i)
  centered := by simp_rw [← map_smul, ← map_sum, x.centered, map_zero]

private theorem read_map [MeasurableSpace α] (J : Measure (Space n × α)) [IsFiniteMeasure J]
    (ρ : Measure α) [IsFiniteMeasure ρ] (d : Space n ≃ᵐ Space n) :
    ListIndex.info (J.map (Prod.map d id)) ρ = ListIndex.info J ρ := by
  let f : Space n × α ≃ᵐ Space n × α := MeasurableEquiv.prodCongr d (MeasurableEquiv.refl _)
  have he : (J.map (Prod.map d id)).fst = J.fst.map d := by
    rw [Measure.fst, Measure.map_map measurable_fst (d.measurable.prodMap measurable_id),
      Measure.fst, Measure.map_map d.measurable measurable_fst]
    rfl
  have hp := Measure.map_prod_map J.fst ρ d.measurable measurable_id
  rw [Measure.map_id] at hp
  rw [ListIndex.info, he, hp]
  exact (Channel.kl_rearrange J (J.fst.prod ρ) f).symm

theorem block_info (x : Word n) (T : κ → ℝ) (hT : ∀ i, 0 < T i) :
    let I := ListIndex.info (block e x.p.dist x.X id T) x.p.dist
    I ≠ ∞ ∧ 2 * I.toReal = (whiten e x T).H 1 := by
  let d : Space n ≃ᵐ Space n :=
    ⟨⟨rootMap e T, inverseRoot e T, inv_rootMap e T hT, rootMap_inv e T hT⟩,
      (rootMap e T).continuous.measurable, (inverseRoot e T).continuous.measurable⟩
  let X : x.I → Space n := fun i => inverseRoot e T (x.X i)
  have hm : Measurable (fun z : x.I × Space n => (X z.1 + z.2,id z.1)) :=
    (((measurable_of_finite X).comp measurable_fst).add measurable_snd).prodMk measurable_fst
  have hp : IsFiniteMeasure (added x.p.dist X id 1) := by unfold added; infer_instance
  have he : (added x.p.dist X id 1).map (Prod.map d id) = block e x.p.dist x.X id T := by
    have hg := Measure.map_prod_map x.p.dist (stdGaussian (Space n)) measurable_id d.measurable
    rw [Measure.map_id] at hg
    have hv : Measurable (fun z : x.I × Space n => (x.X z.1 + z.2,id z.1)) :=
      (((measurable_of_finite x.X).comp measurable_fst).add measurable_snd).prodMk measurable_fst
    unfold FineInformation.added
    erw [Measure.map_map (d.measurable.prodMap measurable_id) hm,
      show normal n 1 = stdGaussian (Space n) by simp [normal], block, HeatBlocks.gaussian,
      hg, Measure.map_map hv (measurable_id.prodMap d.measurable)]
    congr 1
    funext z
    refine Prod.ext ?_ rfl
    change rootMap e T (inverseRoot e T (x.X z.1) + z.2) = x.X z.1 + rootMap e T z.2
    rw [map_add, rootMap_inv e T hT]
  dsimp only
  rw [← he, read_map]
  have hw := word_info (whiten e x T) zero_lt_one
  simp only [log_one, mul_zero, sub_zero] at hw
  exact hw

end Six.FineBlock
