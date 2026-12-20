import Six.RealStopFrame
import Six.RealStopHold
import Six.RealFlowReading
import Six.RealFlowNormalize

/-! Initial and terminal identities for a measured entrance reading.
The coupling already equates the kept coordinates at the final heat.
Only the two physical law identifications are needed at the endpoints. -/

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
    (x y : Word n) {β₀ S₀ : d.Index → ℝ} {a : Classes ι κ E A}
    {X : RealFlow.Input (Space n) μ} {W : RealFlow.Input (Space n) ρ}
    {U : Λ → Space (MeanDegrade.count d w i)}
    {L : Λ → Space (Fintype.card (MeanDegrade.bothLow d w))}
    {Y : Λ → Space (Fintype.card (parts d w i))}

local notation "row" => assigned d w i
local notation "σ" => axes d w i x v
local notation "e" => FrameLabel.direct d w i
local notation "Z" => tags d w i
local notation "S" => RealFlow.extend row S₀ (fun _ => 2 * b.d)
local notation "R" => rootMap e (factors row k v b)
local notation "M" => RealFlow.signal row e k v b β₀ (RealFlow.Input.X W) (RealFlow.Input.Q W) b.ell
local notation "J" => readingLaw e S ρ (R ∘ M)
local notation "H" => startLaw e x y Z k v c
local notation "B" => RealFlow.extend row S₀ (variance k v b 1)
local notation "N" => RealFlow.signal row e k v b β₀ (RealFlow.Input.X X) (RealFlow.Input.Q X) 1

variable (q : RealFlow.Experiment a k v f r j b (assigned d w i)
    (FrameLabel.direct d w i) β₀ S₀ X W Ξ)

abbrev normalized := (q.reading m hv hg).normalize n (Kept.cross x y e Z v k.θ)

theorem experiment_start (h : readingLaw e B μ N = H) :
    (normalized hv hg m x y q).ψ 1 = Kept.psi x y e Z k v c :=
  flow_start x y c e Z e row k v b β₀ S₀ hv m q.kept X.mx X.ix X.mq X.iq h

set_option maxHeartbeats 850000 in
theorem experiment_stop (hc : c^2 = v.g) (hstart : readingLaw e B μ N = H)
    (hu : Measurable U) (hl : Measurable L) (hy : Measurable Y) (hi : MemLp Y 2 η)
    (h : ((J).map σ).map MeasurableEquiv.prodAssoc =
      MeanDegrade.initialLaw d w i k v b η U L Y) (o : Observation) :
    (MeanDegrade.initial d w i k v b η U L Y o).ψ₀ =
      (normalized hv hg m x y q).φ b.ell +
        entropyShift k v f j b false + entropyShift k v f j b true := by
  have ht := q.transport b.ell ⟨le_rfl,by unfold Heats.ell; linarith only [b.η_pos]⟩
  have hp := hold d w i k v b x β₀ S₀ X.mx X.mq W.mx W.mq
    (q.actual b.ell) (q.replaced b.ell) ht.observed ht.kept
  rw [hstart] at hp
  exact frame_stop d w i k v f j b hv x y β₀ S₀ hc q.kept q.count
    hu hl hy hi W.mx W.ix W.mq W.iq h hp o

end Six.EntranceReal.Stop
