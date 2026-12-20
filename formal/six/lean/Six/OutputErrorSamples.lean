import Six.OutputErrorTurn

/-! # Two conditional laws of one physical pair of noises

Sample the latent state first, then the noise of the clean pilot and
the independent noise of the extra reading. The retained experiment
uses the observed innovation as part of its latent state. The second
rotated noise remains independent after this change of coordinates.
-/

noncomputable section
namespace Six.OutputError

open Letters MeasureTheory ProbabilityTheory Real
open scoped ENNReal ProbabilityTheory RealInnerProductSpace

variable {E Ω B ι : Type} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace Ω] [MeasurableSpace B] (e : OrthonormalBasis ι ℝ E)
    (ρ : Measure Ω) [IsProbabilityMeasure ρ] {L : Ω → B} {τ d : ℝ}

local notation "γ" => stdGaussian E

def sampleMap (L : Ω → B) (z : Ω × E) := (L z.1,z.1,z.2)

def orient (τ d : ℝ) (z : (Ω × E) × E) :=
  let n := noises τ d (z.1.2,z.2)
  ((z.1.1,n.1),n.2)

def fineSample (L : Ω → B) (z : (Ω × E) × E) := (sampleMap L z.1,z.2)

def coarseSample (L : Ω × E → B) (τ d : ℝ) (z : (Ω × E) × E) :=
  sampleMap L (orient τ d z)

include e in
theorem orient_preserves (ht : 0 < τ) (hd : 0 < d) :
    MeasurePreserving (orient τ d) ((ρ.prod γ).prod γ) ((ρ.prod γ).prod γ) := by
  have hh := measurePreserving_prodAssoc ρ γ γ
  exact hh.symm.comp (((MeasurePreserving.id ρ).prod (noises_law e ht hd)).comp hh)

variable [StandardBorelSpace Ω] [Nonempty Ω]

theorem sample_preserves (hL : Measurable L) :
    MeasurePreserving (sampleMap L) (ρ.prod γ)
      (experiment (ρ.map L) (condDistrib id L ρ) E) := by
  have := (Measure.isProbabilityMeasure_map_iff hL.aemeasurable).mpr
    (inferInstance : IsProbabilityMeasure ρ)
  have he : MeasurePreserving (fun z => (L z,z)) ρ ((ρ.map L) ⊗ₘ condDistrib id L ρ) :=
    ⟨hL.prodMk measurable_id,(compProd_map_condDistrib hL.aemeasurable
      measurable_id.aemeasurable).symm⟩
  exact (experiment_assoc _ _).comp (he.prod (MeasurePreserving.id γ))

theorem fine_preserves (hL : Measurable L) :
    MeasurePreserving (fineSample L) ((ρ.prod γ).prod γ)
      ((experiment (ρ.map L) (condDistrib id L ρ) E).prod γ) :=
  (sample_preserves ρ hL).prod (MeasurePreserving.id γ)

include e in
theorem coarse_preserves {C : Ω × E → B} (hC : Measurable C) (ht : 0 < τ) (hd : 0 < d) :
    MeasurePreserving (coarseSample C τ d) ((ρ.prod γ).prod γ)
      (experiment ((ρ.prod γ).map C) (condDistrib id C (ρ.prod γ)) E) :=
  (sample_preserves (ρ.prod γ) hC).comp (orient_preserves e ρ ht hd)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem latent_state (hL : Measurable L) {X : Ω → E} (hX : MemLp X 2 ρ) :
    MemLp X 2 (condDistrib id L ρ ∘ₘ ρ.map L) := by
  rw [condDistrib_comp_map hL.aemeasurable measurable_id.aemeasurable,Measure.map_id]
  exact hX

end Six.OutputError
