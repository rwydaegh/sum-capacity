import Six.RealStopSmooth
import Six.RealFlowRows
import Six.EntranceRealKept

/-! Initial endpoint of a joint heat path. The finite-word and
continuous-center descriptions can use different diagonal noise
profiles. Only equality of the resulting observation laws is needed. -/

noncomputable section
namespace Six.EntranceReal.Stop

open MeasureTheory ProbabilityTheory Letters Letters.Channel HeatBlocks Comparison Comparison.TwoRows Real

variable {ι κ E Ω : Type} [Fintype κ] [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → E} (e : OrthonormalBasis κ ℝ E) (S : κ → ℝ)

section Finite

variable {α : Type} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (p : Entropy.Law α) (x : α → E)

theorem finite_law (hs : ∀ i, 0 < S i) :
    HeatBlocks.H e p x S = physicalEntropy (HeatBlocks.law e p x S) -
      Module.finrank ℝ E * (1 + log (2 * π)) := by
  have hi : MemLp x 2 p.dist := (memLp_two_iff_integrable_sq_norm
    (measurable_of_finite x).aestronglyMeasurable).mpr Integrable.of_finite
  rw [finite_normalize e S p x, show HeatBlocks.law e p x S = readingLaw e S p.dist x from rfl,
    entropy_reading e S hs (measurable_of_finite x) hi]

theorem same_law (e' : OrthonormalBasis ι ℝ E) (T : ι → ℝ)
    (hs : ∀ i, 0 < S i) (ht : ∀ i, 0 < T i)
    (hx : Measurable X) (hi : MemLp X 2 μ)
    (h : readingLaw e S μ X = HeatBlocks.law e' p x T) :
    RealFlow.H e μ X S - Module.finrank ℝ E = HeatBlocks.H e' p x T := by
  rw [flow_law e S hs hx hi, h, finite_law e' T p x ht]
  ring

end Finite

variable {n : ℕ} (x y : Word n) (a : ℝ)
    (e₀ : OrthonormalBasis ι ℝ (Space n)) (z : ι → Bool × Bool)
    (e₁ : OrthonormalBasis κ ℝ (Space n)) (row : κ → Option Bool)
    (k : Constants) (v : Reference) (b : Heats)
    (β₀ S₀ : κ → ℝ) {δ : ℝ} (hv : Valid v δ) (m : Smoothing k b)
    {U Q : Ω → Space n}

local notation "T" => RealFlow.extend row S₀ (variance k v b 1)
local notation "Y" => RealFlow.signal row e₁ k v b β₀ U Q 1

include hv m in
theorem flow_start (hk : ∀ i, row i = none → 0 < S₀ i)
    (hu : Measurable U) (hi : MemLp U 2 μ) (hq : Measurable Q) (hj : MemLp Q 2 μ)
    (h : readingLaw e₁ T μ Y =
      HeatBlocks.law e₀ (x.join y a).p (x.join y a).X (Kept.heated z k v)) :
    RealFlow.curve row e₁ μ k v b β₀ S₀ U Q (variance k v b) 1 - n -
      Kept.cross x y e₀ z v k.θ = Kept.psi x y e₀ z k v a := by
  have hs : ∀ i, 0 < (T) i := by
    rw [variance_one]
    exact RealFlow.extend_pos row hk (fun l => (initial_bounds k v b m hv l).1)
  have ht (i : ι) : 0 < Kept.heated z k v i := by
    unfold Kept.heated
    split
    · exact hv.hg
    · exact add_pos_of_pos_of_nonneg hv.hg k.θ_nonneg
  let C := FineRotation.diag e₁ (RealFlow.extend row β₀ (amp k v b 1))
  have hy : Measurable (Y) := hu.add (C.continuous.measurable.comp hq)
  have hy' : MemLp (Y) 2 μ := hi.add (hj.continuousLinearMap_comp C)
  have he := same_law e₁ T _ _ e₀ _ hs ht hy hy' h
  rw [show Module.finrank ℝ (Space n) = n by simp [Space]] at he
  exact congrArg (fun u => u - Kept.cross x y e₀ z v k.θ) he

end Six.EntranceReal.Stop
