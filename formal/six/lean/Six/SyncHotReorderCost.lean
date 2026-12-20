import Six.MeanDegradePacking

/-! The hot cost is unchanged by reordering the two blocks separately.
The noisy side marginal is transported along with the full reading. -/

noncomputable section
namespace Six.SyncHot

open MeasureTheory ProbabilityTheory InformationTheory Letters Letters.Channel
  GaussianInputs SyncJoin

variable {l m p q : ℕ}

theorem normal_iso (e : Space l ≃ₗᵢ[ℝ] Space p) (h : ℝ) :
    MeasurePreserving e.toMeasurableEquiv (normal l h) (normal p h) := by
  refine ⟨e.continuous.measurable,?_⟩
  change (normal l h).map e = _
  rw [normal,normal,Measure.map_map e.continuous.measurable (by fun_prop),
    ← stdGaussian_map e,Measure.map_map (by fun_prop) e.continuous.measurable]
  congr 1
  funext z
  exact map_smul e _ z

variable (f : Space l ≃ᵐ Space p) (g : Space m ≃ᵐ Space q)
    (hf : ∀ a b, f (a+b) = f a + f b) (hg : ∀ a b, g (a+b) = g a + g b)
    (h₁ : ∀ t, MeasurePreserving f (normal l t) (normal p t))
    (h₂ : ∀ t, MeasurePreserving g (normal m t) (normal q t))

theorem reference (μ : Measure (Space l × Space m)) [IsProbabilityMeasure μ]
    {t : ℝ} (ht : MeasurePreserving f (normal l t) (normal p t)) :
    ((normal l t).prod μ.snd).map (MeasurableEquiv.prodCongr f g) =
      (normal p t).prod (μ.map (MeasurableEquiv.prodCongr f g)).snd := by
  have he : (μ.map (MeasurableEquiv.prodCongr f g)).snd = μ.snd.map g := by
    rw [Measure.snd,Measure.map_map measurable_snd (MeasurableEquiv.prodCongr f g).measurable,
      Measure.snd,Measure.map_map g.measurable measurable_snd]
    rfl
  rw [he,← ht.map_eq,Measure.map_prod_map _ _ f.measurable g.measurable]
  rfl

variable {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : Ω → Space l} {Y : Ω → Space m}

include hf hg h₁ h₂ in
theorem map_readings (hx : Measurable X) (hy : Measurable Y) (H : ℝ) :
    (readings μ X Y (normal l H) (normal m H)).map (MeasurableEquiv.prodCongr f g) =
      readings μ (f ∘ X) (g ∘ Y) (normal p H) (normal q H) := by
  have he := (MeasurePreserving.id μ).prod ((h₁ H).prod (h₂ H))
  rw [readings,readings,← he.map_eq,
    Measure.map_map (read_meas (f.measurable.comp hx) (g.measurable.comp hy)) he.measurable,
    Measure.map_map (MeasurableEquiv.prodCongr f g).measurable (read_meas hx hy)]
  congr 1
  funext z
  exact Prod.ext (hf _ _) (hg _ _)

include hf hg h₁ h₂ in
theorem hot_congr (hx : Measurable X) (hy : Measurable Y) (P H : ℝ) :
    hot μ X Y P H = hot μ (f ∘ X) (g ∘ Y) P H := by
  let J := readings μ X Y (normal l H) (normal m H)
  let : IsProbabilityMeasure J := readings_prob hx hy _ _
  have he := Channel.kl_rearrange J ((normal l (P+H)).prod J.snd)
    (MeasurableEquiv.prodCongr f g)
  rw [reference _ _ J (h₁ _)] at he
  unfold J at he
  rw [map_readings f g hf hg h₁ h₂ μ hx hy] at he
  exact congrArg (fun z => 2 * z.toReal) he

end Six.SyncHot
