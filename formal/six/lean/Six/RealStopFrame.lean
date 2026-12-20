import Six.RealStopEnd
import Six.RealStopSlots

/-! The stopping equality for either direct frame. After fixing the
receiver, the measured frame supplies every coordinate count, the
Jacobian of the split, and both kept power formulas. -/

noncomputable section
namespace Six.EntranceReal.Stop

open MeasureTheory ProbabilityTheory Letters.Channel Real Comparison Comparison.TwoRows
  FrameLabel HeatBlocks
open scoped Classical RealInnerProductSpace

variable {Ω Λ : Type} [MeasurableSpace Ω] [MeasurableSpace Λ]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {η : Measure Λ} [IsProbabilityMeasure η]
    {n : ℕ} {P Q : Space n →ₗ[ℝ] Space n} (d : Planes.Decomposition P Q)
    (w : ℝ) (i : Bool) (k : Constants) (v : Reference) (f : Frame) (j : Row) (b : Heats)
    {δ c : ℝ} (hv : Valid v δ) (x y : Word n)
    (β₀ S₀ : d.Index → ℝ) {X W : Λ → Space n}
    {U : Ω → Space (MeanDegrade.count d w i)}
    {L : Ω → Space (Fintype.card (MeanDegrade.bothLow d w))}
    {Y : Ω → Space (Fintype.card (parts d w i))}

local notation "row" => assigned d w i
local notation "σ" => axes d w i x v
local notation "e" => FrameLabel.direct d w i
local notation "Z" => tags d w i
local notation "S" => RealFlow.extend row S₀ (fun _ => 2 * b.d)
local notation "R" => rootMap e (factors row k v b)
local notation "M" => RealFlow.signal row e k v b β₀ X W b.ell
local notation "J" => readingLaw e S η (R ∘ M)
local notation "H" => startLaw e x y Z k v c

theorem assigned_counts (hf : f.nE = Frames.nE d w)
    (hj : j.n = ((if i then Frames.n₁ d w else Frames.n₂ d w : ℕ) : ℝ)) :
    JointCounts row f j := by
  intro q
  rw [assigned_card]
  cases q
  · exact hj.symm
  · exact hf.symm

include hv in
theorem frame_stop (hc : c^2 = v.g) (hk : ∀ t, row t = none → 0 < S₀ t)
    (hcount : JointCounts row f j)
    (hu : Measurable U) (hl : Measurable L) (hy : Measurable Y) (hi : MemLp Y 2 μ)
    (hx : Measurable X) (hx' : MemLp X 2 η) (hw : Measurable W) (hw' : MemLp W 2 η)
    (h : ((J).map σ).map MeasurableEquiv.prodAssoc =
      MeanDegrade.initialLaw d w i k v b μ U L Y)
    (hp : ((J).map σ).fst = ((H).map σ).fst) (o : Observation) :
    (MeanDegrade.initial d w i k v b μ U L Y o).ψ₀ =
      (RealFlow.curve row e η k v b β₀ S₀ X W (target k v b) b.ell - n -
        Kept.cross x y e Z v k.θ) +
        entropyShift k v f j b false + entropyShift k v f j b true := by
  rw [Measure.fst,Measure.fst,Measure.map_map measurable_fst (σ).measurable,
    Measure.map_map measurable_fst (σ).measurable] at hp
  have ha := congrArg (Measure.map Prod.fst) hp
  have hl' := congrArg (Measure.map Prod.snd) hp
  rw [Measure.map_map measurable_fst (measurable_fst.comp (σ).measurable),
    Measure.map_map measurable_fst (measurable_fst.comp (σ).measurable)] at ha
  rw [Measure.map_map measurable_snd (measurable_fst.comp (σ).measurable),
    Measure.map_map measurable_snd (measurable_fst.comp (σ).measurable)] at hl'
  exact flow_stop d w i k v f j b hv x y e Z e row σ β₀ S₀ hc hk
    hcount (axes_dim d w i x v) hu hl hy hi hx hx' hw hw'
    (axes_volume d w i x v) h (private_card d w i) (common_card d w i)
    (private_energy d w i x v) (common_energy d w i x v) ha hl' o

end Six.EntranceReal.Stop
