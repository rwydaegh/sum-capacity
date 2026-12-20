import Six.RealFlowInput

/-! The two physical vectors are a sufficient sample space for
the trial path. This makes its latent law standard Borel even
when the original disclosure space was arbitrary. -/

noncomputable section
namespace Six.EntranceReal.RealFlow.Input

open MeasureTheory ProbabilityTheory Comparison Comparison.TwoRows Finset
open scoped RealInnerProductSpace

variable {κ Ω E : Type} [Fintype κ] [MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure Ω}
    (y : Input E μ) (row : κ → Option Bool) (e : OrthonormalBasis κ ℝ E)
    (k : Constants) (v : Reference) (b : Heats) (β₀ : κ → ℝ)

def pair (ω : Ω) : E × E := (y.X ω,y.Q ω)

abbrev law := μ.map y.pair

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem pair_meas : Measurable y.pair := y.mx.prodMk y.mq

instance [IsProbabilityMeasure μ] : IsProbabilityMeasure y.law :=
  (Measure.isProbabilityMeasure_map_iff y.pair_meas.aemeasurable).mpr inferInstance

def packed : Input E y.law where
  X := Prod.fst
  Q := Prod.snd
  mx := measurable_fst
  mq := measurable_snd
  ix := (memLp_map_measure_iff measurable_fst.aestronglyMeasurable
    y.pair_meas.aemeasurable).mpr y.ix
  iq := (memLp_map_measure_iff measurable_snd.aestronglyMeasurable
    y.pair_meas.aemeasurable).mpr y.iq

theorem packed_centers (u : ℝ) :
    y.law.map (y.packed.centers row e k v b β₀ u) = μ.map (y.centers row e k v b β₀ u) :=
  Measure.map_map (y.packed.measurable row e k v b β₀ u) y.pair_meas

theorem packed_power (f : Frame) (j : Row) (hy : y.Power row e k v f j) :
    y.packed.Power row e k v f j := by
  intro l
  refine Eq.trans ?_ (hy l)
  refine sum_congr rfl fun r _ => ?_
  have h : Measurable (fun z : E × E => ⟪e r,z.2⟫^2) := by fun_prop
  exact integral_map y.pair_meas.aemeasurable h.aestronglyMeasurable

end Six.EntranceReal.RealFlow.Input
