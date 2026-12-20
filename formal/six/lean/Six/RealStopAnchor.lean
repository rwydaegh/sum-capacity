import Six.RealStopObserved
import Six.RealStopExperiment
import Six.RealFlowPacked

/-! A packed trial on an arbitrary sample space. Keep the actual
input abstract when identifying its initial law. -/

noncomputable section
namespace Six.EntranceReal.Stop

open MeasureTheory ProbabilityTheory Letters.Channel Real Comparison Comparison.TwoRows
  FrameLabel HeatBlocks
open scoped Classical RealInnerProductSpace

variable {ι κ E A Ω Ω' Ξ Λ : Type} [Fintype ι] [Fintype κ]
    [MeasurableSpace A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace Ξ] [MeasurableSpace Λ]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ρ : Measure Ω'} [IsProbabilityMeasure ρ]
    {η : Measure Λ} [IsProbabilityMeasure η]
    {n : ℕ} {P Q : Space n →ₗ[ℝ] Space n} {d : Planes.Decomposition P Q}
    {w : ℝ} {i : Bool} {k : Constants} {v : Reference} {f : Frame} {r j : Row} {b : Heats}
    {δ c : ℝ} (hv : Valid v δ) (hg : 5*v.g ≤ b.η₀) (m : Smoothing k b)
    (x y : Word n) {a : Classes ι κ E A}
    {X : RealFlow.Input (Space n) μ} {W : RealFlow.Input (Space n) ρ}
    {U : Λ → Space (MeanDegrade.count d w i)}
    {L : Λ → Space (Fintype.card (MeanDegrade.bothLow d w))}
    {Y : Λ → Space (Fintype.card (parts d w i))}

local notation "β₀" => (fun _ : d.Index => (1 : ℝ))
local notation "S₀" => initialKept d w k v
local notation "row" => assigned d w i
local notation "σ" => axes d w i x v
local notation "e" => FrameLabel.direct d w i
local notation "Z" => tags d w i
local notation "S" => RealFlow.extend row S₀ (fun _ => 2 * b.d)
local notation "R" => rootMap e (factors row k v b)
local notation "M" => RealFlow.signal row e k v b β₀ (RealFlow.Input.X W) (RealFlow.Input.Q W) b.ell
local notation "J" => readingLaw e S ρ (R ∘ M)
local notation "H" => startLaw e x y Z k v c

variable (q : RealFlow.Experiment a k v f r j b (assigned d w i)
    (FrameLabel.direct d w i) (fun _ => 1) (initialKept d w k v) X W.packed Ξ)

theorem lifted_start (h : lawAtOne X d w i k v b = H) :
    (normalized hv hg m x y q).ψ 1 = Kept.psi x y e Z k v c :=
  experiment_start hv hg m x y q h

theorem lifted_stop (hc : c^2 = v.g) (hstart : lawAtOne X d w i k v b = H)
    (hu : Measurable U) (hl : Measurable L) (hy : Measurable Y) (hi : MemLp Y 2 η)
    (h : ((J).map σ).map MeasurableEquiv.prodAssoc =
      MeanDegrade.initialLaw d w i k v b η U L Y) (o : Observation) :
    (MeanDegrade.initial d w i k v b η U L Y o).ψ₀ =
      (normalized hv hg m x y q).φ b.ell +
        entropyShift k v f j b false + entropyShift k v f j b true := by
  refine experiment_stop hv hg m x y q hc hstart hu hl hy hi ?_ o
  have he := readingLaw_comp_eq e S (R).continuous.measurable
    (W.packed.measurable row e k v b β₀ b.ell) (W.measurable row e k v b β₀ b.ell)
    (W.packed_centers row e k v b β₀ b.ell)
  exact (congrArg (fun ν => (ν.map σ).map MeasurableEquiv.prodAssoc) he).trans h

end Six.EntranceReal.Stop
