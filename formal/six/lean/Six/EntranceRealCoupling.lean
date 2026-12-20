import Six.EntranceRealDistance
import Six.EntranceRealSupport
import Six.EntranceRealReading

/-! A true and a trial observation on the conditional Gaussian
transport plan. The support inequality compares their actual
densities. It does not require the pilot to be a finite variable. -/

noncomputable section
namespace Six.EntranceReal.Classes

open MeasureTheory ProbabilityTheory HeatBlocks Letters Letters.Channel
  Comparison Comparison.TwoRows Finset Real
open scoped ENNReal ProbabilityTheory RealInnerProductSpace

variable {ι κ Ω : Type} [Fintype ι] [Fintype κ]
    [MeasurableSpace Ω] {n : ℕ} (a : Classes ι κ (Space n) Ω)
    (k : Constants) (v : Reference) (b : Heats)
    (m : Smoothing k b) {δ u : ℝ} (hv : Valid v δ) (hg : 5*v.g ≤ b.η₀)
    [MeasurableSpace ι] [MeasurableSingletonClass ι]

def displacement (u : ℝ) (z : Ω × (Space n × Space n)) :=
  inverseRoot a.e (a.reference k v b u) (z.2.1-z.2.2)

variable {A : Type} [MeasurableSpace A]

include hv hg m in
omit [MeasurableSingletonClass ι] in
theorem integrated (hu : u ∈ Set.Icc b.ell 1) (c : Plan a k v b u)
    (hi : ∀ l, Integrable (fun z => a.blockDistance l z.2) (a.μ ⊗ₘ c.K))
    (o : Mixture.Observation (a.μ ⊗ₘ c.K) (a.displacement k v b u) A) :
    o.actualEntropy ≤ o.trialEntropy + 2 * o.pairing +
      ∑ l, c.average a k v b l / target k v b u l := by
  let := a.prob
  have he (z : Ω × (Space n × Space n)) : ‖a.displacement k v b u z‖^2 =
      ∑ l, a.blockDistance l z.2 / target k v b u l :=
    a.distance_eq k v b m hv hg hu z.2
  have hd : Integrable (fun z => ‖a.displacement k v b u z‖^2) (a.μ ⊗ₘ c.K) := by
    simp_rw [he]
    exact integrable_finsetSum _ fun l _ => (hi l).div_const _
  have hs := o.support hd
  simp_rw [he] at hs
  rw [integral_finsetSum _ (fun l _ => (hi l).div_const _)] at hs
  simp_rw [integral_div] at hs
  exact hs

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

include hv hg m in
/-- The premise identifies the displacement and the score pairing
on an arbitrary plan with finite block costs. Its information cost
and entropy inequality are consequences. -/
theorem coupling (hu : u ∈ Set.Icc b.ell (1-b.η₀))
    (f : Frame) (i j : Row) (s : Bool → Scores H) (ψ φ : ℝ)
    (h : ∀ c : Plan a k v b u, (∀ l, Integrable (fun z => a.blockDistance l z.2) (a.μ ⊗ₘ c.K)) →
      ∃ (o : Mixture.Observation (a.μ ⊗ₘ c.K) (a.displacement k v b u) A) (D : Bool → H),
        ψ - φ = o.actualEntropy - o.trialEntropy ∧ o.pairing = ∑ l, ⟪(s l).S,D l⟫ ∧
        ∀ l, ⟪(s l).Q,D l⟫ = 0 ∧
          ‖(s l).Z+D l‖^2 = noiseExcess v i j l + length f j l * target k v b u l ∧
          ‖D l‖^2 = c.average a k v b l) :
    ∃ D : Bool → H,
      (∀ l, ⟪(s l).Q,D l⟫ = 0 ∧
        ‖(s l).Z+D l‖^2 = noiseExcess v i j l + length f j l * target k v b u l) ∧
      (∑ l, ‖D l‖^2/target k v b u l) ≤ a.divergence k v b u ∧
      ψ ≤ φ + ∑ l, (2*⟪(s l).S,D l⟫ + ‖D l‖^2/target k v b u l) := by
  have hu' := late_mem b hu
  obtain ⟨c,hi,hc⟩ := a.couple k v b m hv hg hu'
  obtain ⟨o,D,hd,hp,hD⟩ := h c hi
  refine ⟨D,fun l => ⟨(hD l).1,(hD l).2.1⟩,?_,?_⟩
  · simp_rw [fun l => (hD l).2.2]
    exact hc
  · simp_rw [fun l => (hD l).2.2]
    rw [sum_add_distrib,← mul_sum,← hp]
    linarith only [hd,a.integrated k v b m hv hg hu' c hi o]

end Six.EntranceReal.Classes
