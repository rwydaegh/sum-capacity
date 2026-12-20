import Six.OutputErrorPrecision
import Letters.ChannelInfo

/-! # The short precision interval as a conditional entropy difference

This identifies the tag-kernel reading with the ordinary smoothed
conditional entropy on the original sample space. Adding independent
noise to side information can only increase that entropy.
-/

noncomputable section
namespace Six.OutputError.Gaussian

open Letters Letters.Channel MeasureTheory ProbabilityTheory Smoothed Real
open scoped ENNReal ProbabilityTheory RealInnerProductSpace

variable {α β κ Ω U Ξ : Type} [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
    [MeasurableSpace β] [MeasurableSpace Ω] [MeasurableSpace U] [MeasurableSpace Ξ]
    [Fintype κ] {n : ℕ} (e : OrthonormalBasis κ ℝ (Space n))
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ν : Measure Ξ} [IsProbabilityMeasure ν]
    {L : Ω → β} {T : Ω → α} {X : α → Space n} {Y : Ω → Space n}

theorem averaged_reading {M w : ℝ} (hL : Measurable L) (hT : Measurable T)
    (hX : Measurable X) (hM : ∀ a, ‖X a‖ ≤ M) (hw : 0 < w) :
    (∫ b, reading e (condDistrib T L μ b) X w ∂μ.map L) =
      2 * (entropyGiven μ L (fun z => (√w)⁻¹ • X (T z)) -
        entropy (Measure.dirac (0 : Space n)) id) := by
  let f (z) := (√w)⁻¹ • X z
  have hf : Measurable f := hX.const_smul (√w)⁻¹
  have := (Measure.isProbabilityMeasure_map_iff hL.aemeasurable).mpr
    (inferInstance : IsProbabilityMeasure μ)
  let K := condDistrib T L μ
  have hi (ρ : Measure α) [IsProbabilityMeasure ρ] : MemLp X 2 ρ :=
    MemLp.of_bound hX.aestronglyMeasurable M (ae_of_all _ hM)
  have he (b) : reading e (K b) X w =
      2 * (entropy (K b) f - entropy (Measure.dirac (0 : Space n)) id) := by
    rw [reading_eq e (K b) hX (hi (K b)) hw,entropyGiven_zero _ measurable_id]
  have hu := conditional_integrable (ν := μ.map L) (K := K) hf
    ((hi _).const_smul (√w)⁻¹).norm.integrable_sq
  change (∫ b, reading e (K b) X w ∂μ.map L) =
    2*(entropyGiven μ L (f ∘ T) - entropy (Measure.dirac (0 : Space n)) id)
  simp_rw [he]
  rw [integral_const_mul,integral_sub hu (integrable_const _),integral_const,
    probReal_univ,one_smul,entropyGiven_comp hL hT hf]
  rfl

theorem same_label {C : Ω → U} (hL : Measurable L) (hC : Measurable C)
    (hy : Measurable Y) (hi : MemLp Y 2 μ) {f : β → U} {g : U → β}
    (hf : Measurable f) (hg : Measurable g)
    (he : C = f ∘ L) (he' : L = g ∘ C) :
    entropyGiven μ L Y = entropyGiven μ C Y := by
  apply le_antisymm
  · rw [he]
    exact entropyGiven_refinement hL hy hi.norm.integrable_sq hf
  · rw [he']
    exact entropyGiven_refinement hC hy hi.norm.integrable_sq hg

theorem given_pull {p : Ξ → Ω} (hp : MeasurePreserving p ν μ)
    (hL : Measurable L) (hy : Measurable Y) :
    entropyGiven ν (L ∘ p) (Y ∘ p) = entropyGiven μ L Y := by
  have he : ν.map (L ∘ p) = μ.map L := by
    rw [← Measure.map_map hL hp.measurable,hp.map_eq]
  have hh : condDistrib (Y ∘ p) (L ∘ p) ν = condDistrib Y L μ := by
    unfold condDistrib
    congr 1
    change ν.map ((fun z => (L z,Y z)) ∘ p) = _
    rw [← Measure.map_map (hL.prodMk hy) hp.measurable,hp.map_eq]
  rw [entropyGiven,entropyGiven,he,hh]

end Six.OutputError.Gaussian
