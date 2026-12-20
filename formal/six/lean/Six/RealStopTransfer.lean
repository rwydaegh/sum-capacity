import Six.RealStopVolume
import Six.FineBlockNoise

/-! The reading law depends on the distribution of its center. An
independent diagonal Gaussian already in this center adds to the
fresh variance axis by axis. -/

noncomputable section
namespace Six.EntranceReal.Stop

open MeasureTheory ProbabilityTheory HeatBlocks Letters.Channel

variable {ι E Ω Λ : Type} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace Ω] [MeasurableSpace Λ]
    (e : OrthonormalBasis ι ℝ E) (S : ι → ℝ)
    {μ : Measure Ω} {ν : Measure Λ} {f : Ω → E} {g : Λ → E}

theorem readingLaw_map (hm : Measurable f) :
    readingLaw e S μ f = ((μ.map f).prod (gaussian e S)).map
      (fun z => z.1 + z.2) := by
  have hr := (rootMap e S).continuous.measurable
  rw [gaussian, Measure.map_prod_map _ _ hm hr,
    Measure.map_map (show Measurable (fun z : E × E => z.1 + z.2) by fun_prop) (hm.prodMap hr)]
  rfl

theorem readingLaw_eq (hm : Measurable f) (hn : Measurable g) (h : μ.map f = ν.map g) :
    readingLaw e S μ f = readingLaw e S ν g := by
  rw [readingLaw_map e S hm, readingLaw_map e S hn,h]

theorem readingLaw_comp_eq {F : E → E} (hF : Measurable F) (hm : Measurable f)
    (hn : Measurable g) (h : μ.map f = ν.map g) :
    readingLaw e S μ (F ∘ f) = readingLaw e S ν (F ∘ g) := by
  apply readingLaw_eq e S (hF.comp hm) (hF.comp hn)
  rw [← Measure.map_map hF hm, ← Measure.map_map hF hn,h]

section Add
variable {n : ℕ} (u : OrthonormalBasis ι ℝ (Space n)) (T : ι → ℝ)
    [SFinite μ] [IsProbabilityMeasure ν] {X : Λ → Space n} {Y : Ω → Space n}
    {p : Ω → Λ × Space n}

theorem readingLaw_pair (hs : ∀ i, 0 ≤ S i) (ht : ∀ i, 0 ≤ T i)
    (hx : Measurable X) (hy : Measurable Y)
    (hp : MeasurePreserving p μ (ν.prod (gaussian u T)))
    (he : ∀ z, Y z = X (p z).1 + (p z).2) :
    readingLaw u S μ Y = readingLaw u (fun i => T i + S i) ν X := by
  have hadd : Measurable (fun z : Space n × Space n => z.1 + z.2) := by fun_prop
  have hg := FineBlock.gaussian_add u T S ht hs
  have h := ((MeasurePreserving.id ν).prod hg).comp
    ((measurePreserving_prodAssoc ν (gaussian u T) (gaussian u S)).comp
      (hp.prod (MeasurePreserving.id _)))
  have hm := hx.prodMap (measurable_id (α := Space n))
  have h₁ := Measure.map_prod_map μ (gaussian u S) hy measurable_id
  have h₂ := Measure.map_prod_map ν (gaussian u (fun i => T i + S i)) hx measurable_id
  rw [Measure.map_id] at h₁ h₂
  rw [readingLaw_map u S hy,readingLaw_map u _ hx,h₁,h₂,← h.map_eq,
    Measure.map_map hm h.measurable, Measure.map_map hadd
      (hm.comp h.measurable), Measure.map_map hadd
      (hy.prodMap measurable_id)]
  congr 1
  funext z
  change Y z.1 + z.2 = X (p z.1).1 + ((p z.1).2 + z.2)
  rw [he,add_assoc]

end Add
end Six.EntranceReal.Stop
