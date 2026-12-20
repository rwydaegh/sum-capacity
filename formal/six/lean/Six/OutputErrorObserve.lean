import Six.OutputErrorTests
import Six.OutputErrorConditional
import Six.OutputErrorProject

/-! # Projecting a Gaussian score after an extra observation

A score is characterized by pairings with observable tests. Testing
only against the score and the linear correction gives a projection
onto their two-dimensional span. This avoids any regularity condition
on the space of side observations.
-/

noncomputable section
namespace Six.OutputError

open Letters MeasureTheory ProbabilityTheory Real FineRotation
open scoped ENNReal RealInnerProductSpace

variable {E Ω B ι : Type} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace Ω] [MeasurableSpace B] (e : OrthonormalBasis ι ℝ E)
    {μ : Measure Ω} {V : Ω → B} {S F Z N : Ω → E}

local notation "A" => Block ι (Lp ℝ 2 μ)

def Observable (e : OrthonormalBasis ι ℝ E) (μ : Measure Ω) (V : Ω → B) (L : Block ι (Lp ℝ 2 μ)) :=
  ∃ G : B → E, Measurable G ∧ ∃ hG : MemLp (G ∘ V) 2 μ, L = coord e hG

theorem Observable.diagonal {L : A} (h : Observable e μ V L) (a : ι → ℝ) :
    Observable e μ V (scale a L) := by
  obtain ⟨G,hm,hg,rfl⟩ := h
  exact ⟨diag e a ∘ G,(diag e a).measurable.comp hm,
    hg.continuousLinearMap_comp (diag e a),(coord_diag e hg a).symm⟩

theorem observable_test (h : Tests μ V S Z) (hs : MemLp S 2 μ) (hz : MemLp Z 2 μ)
    (a : ι → ℝ) {L : A} (hL : Observable e μ V L) :
    ⟪scale a (coord e hs),L⟫ = ⟪scale a (coord e hz),L⟫ := by
  obtain ⟨G,hm,hg,rfl⟩ := hL
  rw [← coord_diag,← coord_diag,coord_inner,coord_inner]
  simp only [diag_symm]
  exact h (diag e a ∘ G) ((diag e a).measurable.comp hm) (hg.continuousLinearMap_comp _)

theorem score_projection (h : Tests μ V S Z) (h' : Tests μ V F N)
    (hs : MemLp S 2 μ) (hz : MemLp Z 2 μ) (hf : MemLp F 2 μ) (hn : MemLp N 2 μ)
    (a b : ι → ℝ) (H L : A)
    (he : scale b (coord e hn) + H = scale a (coord e hz))
    (hS : Observable e μ V (coord e hs)) (hL : Observable e μ V L) :
    ∃ W : Submodule ℝ A, ∃ _hW : W.HasOrthogonalProjection,
      L ∈ W ∧ W.starProjection (scale b (coord e hf) + H) = scale a (coord e hs) := by
  have hh (T : A) (ht : Observable e μ V T) :
      ⟪scale b (coord e hf)+H,T⟫ = ⟪scale a (coord e hs),T⟫ := by
    rw [inner_add_left,observable_test e h' hf hn b ht,← inner_add_left,he,
      observable_test e h hs hz a ht]
  exact two_tests (hh _ (hS.diagonal e a)) (hh _ hL)


section Conditional

variable [FiniteDimensional ℝ E] {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    (ν : Measure β) [IsProbabilityMeasure ν] (K : Kernel β α) [IsMarkovKernel K]
    {X : α → E}

local notation "P" => experiment ν K E
local notation "D" => β × α × E
local notation "F₀" => (mixed K X ∘ view X)
local notation "Z₀" => (fun z : D => Prod.snd (Prod.snd z))

theorem conditional_tests (hX : Measurable X) :
    Tests P (view X) F₀ Z₀ := fun _ hG hg => conditional_regression ν K hX hG hg

theorem pulled_tests (hX : Measurable X) {T : Ω → D} (hT : MeasurePreserving T μ P) :
    Tests μ (view X ∘ T) (F₀ ∘ T) (Z₀ ∘ T) :=
  (conditional_tests ν K hX).pull (view_meas _ hX) (mixed_lp ν K X hX)
    (noise_lp ν K) hT

theorem pulled_observable (hX : Measurable X) {T : Ω → D} (hT : MeasurePreserving T μ P) :
    Observable e μ (view X ∘ T)
      (coord e ((mixed_lp ν K X hX).comp_measurePreserving hT)) :=
  ⟨mixed K X,mixed_meas K X hX,(mixed_lp ν K X hX).comp_measurePreserving hT,rfl⟩

/-- The extra observation is made from the old observation and fresh
noise. Every retained field may use both. -/
theorem fresh_tests (hX : Measurable X) {T : Ω → D × E}
    (hT : MeasurePreserving T μ ((P).prod (stdGaussian E)))
    {G : (β × E) × E → B} (hG : Measurable G)
    (he : V = fun z => G (view X (T z).1,(T z).2)) :
    Tests μ V (fun z => F₀ (T z).1) (fun z => (T z).1.2.2) := by
  let γ := stdGaussian E
  have hh := (conditional_tests ν K hX).product (ν := γ) (view_meas _ hX)
    (mixed_lp ν K X hX) (noise_lp ν K)
  rw [he]
  exact (hh.pull (((view_meas _ hX).comp measurable_fst).prodMk measurable_snd)
    ((mixed_lp ν K X hX).comp_fst γ) ((noise_lp ν K).comp_fst γ) hT).forget hG

end Conditional

end Six.OutputError
