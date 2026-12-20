import Six.OutputErrorRefinement
import Six.OutputErrorTrial

/-! # Invariance of the mean-reading information

The common coupling need only reproduce each experiment separately.
An invertible change in the side reading preserves the profile at all
positive noise levels.
-/

noncomputable section
namespace Six.OutputError.Gaussian

open Letters Letters.Channel MeasureTheory ProbabilityTheory Smoothed Real
open scoped ENNReal ProbabilityTheory RealInnerProductSpace

variable {α β κ Ω U Ξ Δ : Type} [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
    [MeasurableSpace β] [MeasurableSpace Ω] [MeasurableSpace U] [MeasurableSpace Ξ]
    [MeasurableSpace Δ] [Fintype κ] {n : ℕ} (e : OrthonormalBasis κ ℝ (Space n))
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ν : Measure Ξ} [IsProbabilityMeasure ν]
    {ρ : Measure Δ} [IsProbabilityMeasure ρ]
    {L : Ω → β} {T : Ω → α} {R : Ξ → U} {J : Ξ → α} {X : α → Space n}
    {u : Δ → Ω} {v : Δ → Ξ} {f : β → U} {g : U → β} {M w : ℝ}

theorem profile_transfer (hl : Measurable L) (ht : Measurable T) (hr : Measurable R)
    (hj : Measurable J) (hx : Measurable X) (hm : ∀ i, ‖X i‖ ≤ M)
    (hu : MeasurePreserving u ρ μ) (hv : MeasurePreserving v ρ ν)
    (hf : Measurable f) (hg : Measurable g)
    (he : ∀ z, f (L (u z)) = R (v z)) (he' : ∀ z, g (f z) = z)
    (htj : ∀ z, T (u z) = J (v z)) (hw : 0 < w) :
    disclosureInfo μ e L T X w = disclosureInfo ν e R J X w := by
  let A (z : Ω) := (√w)⁻¹ • X (T z)
  let B (z : Ξ) := (√w)⁻¹ • X (J z)
  have ha : Measurable A := (hx.comp ht).const_smul (√w)⁻¹
  have hb : Measurable B := (hx.comp hj).const_smul (√w)⁻¹
  have hi : MemLp A 2 μ :=
    (MemLp.of_bound (hx.comp ht).aestronglyMeasurable M
      (ae_of_all _ fun z => hm (T z))).const_smul (√w)⁻¹
  have h₁ : R ∘ v = f ∘ L ∘ u := funext fun z => (he z).symm
  have h₂ : L ∘ u = g ∘ R ∘ v := by
    funext z
    simp only [Function.comp_apply,← he,he']
  have h₃ : B ∘ v = A ∘ u := by
    funext z
    simp only [B,A,Function.comp_apply,htj]
  have h₄ := same_label (hl.comp hu.measurable) (hr.comp hv.measurable)
    (ha.comp hu.measurable) (hi.comp_measurePreserving hu) hf hg h₁ h₂
  have h₅ := given_pull hv hr hb
  rw [h₃] at h₅
  have hh : entropyGiven μ L A = entropyGiven ν R B :=
    (given_pull hu hl ha).symm.trans (h₄.trans h₅)
  rw [disclosureInfo,disclosureInfo,averaged_reading e hl ht hx hm hw,
    averaged_reading e hr hj hx hm hw]
  exact congrArg (fun z => 2 * (z - entropy (Measure.dirac (0 : Space n)) id)) hh

end Six.OutputError.Gaussian
