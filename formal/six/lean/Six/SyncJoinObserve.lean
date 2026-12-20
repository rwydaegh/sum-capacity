import Six.SyncJoinLimits
import Six.SyncJoinCosts

/-! No freedom to choose the hot or marginal terms in the limit.
Both are divergences of the observations of the finite words. -/

noncomputable section
namespace Six.SyncJoin

open MeasureTheory ProbabilityTheory InformationTheory Letters Letters.Channel
  GaussianInputs Real Filter
open scoped ENNReal Topology

variable {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ : Measure Ω} {ν : Measure Ξ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {n m k : ℕ} {p h : ℝ} {f : Ω → Ξ}

omit [IsProbabilityMeasure ν] in
theorem hot_comp (hf : MeasurePreserving f μ ν)
    {X : Ξ → Space n} {Y : Ξ → Space m} (hx : Measurable X) (hy : Measurable Y) :
    hot μ (X ∘ f) (Y ∘ f) p h = hot ν X Y p h := by
  let G := normal n h
  let R := normal m h
  have hp := hf.prod (MeasurePreserving.id (G.prod R))
  have he : readings μ (X ∘ f) (Y ∘ f) G R = readings ν X Y G R := by
    rw [readings, readings, ← hp.map_eq, Measure.map_map (read_meas hx hy) hp.measurable]
    rfl
  unfold hot
  dsimp only
  rw [he]

omit [IsProbabilityMeasure ν] in
theorem marginal_comp (hf : MeasurePreserving f μ ν)
    {X : Ξ → Space n} (hx : Measurable X) :
    marginal μ (X ∘ f) p h = marginal ν X p h := by
  have hp := hf.prod (MeasurePreserving.id (normal n h))
  rw [marginal, marginal, ← hp.map_eq, Measure.map_map (side_meas hx) hp.measurable]
  rfl

theorem finite_hot {Z : Ω → Space k} {U : ℕ → Sample μ k}
    (a : Approx μ Z (fun l => (U l).draw)) (hi : MemLp Z 2 μ)
    (A : Space k →L[ℝ] Space n) (B : Space k →L[ℝ] Space m)
    (hh : 0 < h) (hp : 0 < p+h) :
    Tendsto (fun l => hot (U l).word.p.dist (A ∘ (U l).word.X) (B ∘ (U l).word.X) p h)
      atTop (𝓝 (hot μ (A ∘ Z) (B ∘ Z) p h)) := by
  have hl := hot_limit (a.linear A) (a.linear B) (hi.continuousLinearMap_comp A)
    (hi.continuousLinearMap_comp B) hh hp
  have he (t : ℕ) := hot_comp (p := p) (h := h) (U t).law
    (measurable_of_finite (A ∘ (U t).word.X)) (measurable_of_finite (B ∘ (U t).word.X))
  simp_rw [← he]
  exact hl

theorem finite_marginal {Z : Ω → Space k} {U : ℕ → Sample μ k}
    (a : Approx μ Z (fun l => (U l).draw)) (hi : MemLp Z 2 μ)
    (A : Space k →L[ℝ] Space n) (hh : 0 < h) (hp : 0 < p+h) :
    Tendsto (fun l => marginal (U l).word.p.dist (A ∘ (U l).word.X) p h)
      atTop (𝓝 (marginal μ (A ∘ Z) p h)) := by
  have hl := marginal_limit (a.linear A) (hi.continuousLinearMap_comp A) hh hp
  have he (t : ℕ) := marginal_comp (p := p) (h := h) (U t).law
    (measurable_of_finite (A ∘ (U t).word.X))
  simp_rw [← he]
  exact hl

end Six.SyncJoin
