import Six.RealStopAnchor

/-! The initial entropy of the physical path is independent of the
choice of the packed trial. -/

noncomputable section
namespace Six.EntranceReal.Stop

open MeasureTheory ProbabilityTheory Letters.Channel GaussianInputs Real
  Comparison Comparison.TwoRows FrameLabel FrameClean Frames
open scoped Classical RealInnerProductSpace

variable {ι κ E A Ω Ξ Λ : Type} [Fintype ι] [Fintype κ]
    [MeasurableSpace A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace Ω] [MeasurableSpace Ξ] [MeasurableSpace Λ]
    {ρ : Measure Ω} [IsProbabilityMeasure ρ] {η : Measure Λ} [IsProbabilityMeasure η]
    {n : ℕ} {k : Constants} {v : Reference} {t : Scales k v}
    {P Q : Space n →ₗ[ℝ] Space n} {x y : Word n}
    {d : Planes.Decomposition P Q} {w : ℝ} {j : Bool}
    {T : Table t x d w (!j)} {U : Table t y d w j}
    (D : T.PilotDraw) (F : U.PilotDraw)
    {f : Frame} {i z : Row} {b : Heats} {δ a : ℝ}
    (hv : Valid v δ) (hg : 5*v.g ≤ b.η₀) (m : Smoothing k b)
    {C : Classes ι κ E A} (W : RealFlow.Input (Space n) ρ)
    {V : Λ → Space (MeanDegrade.count d w (!j))}
    {L : Λ → Space (Fintype.card (MeanDegrade.bothLow d w))}
    {Y : Λ → Space (Fintype.card (parts d w (!j)))}

local notation "row" => assigned d w (!j)
local notation "e" => FrameLabel.direct d w (!j)
local notation "Z" => tags d w (!j)
local notation "σ" => axes d w (!j) x v
local notation "B" => (fun _ : d.Index => (1 : ℝ))
local notation "H" => initialKept d w k v
local notation "S" => RealFlow.extend row H (fun _ => 2*b.d)
local notation "R" => HeatBlocks.rootMap e (factors row k v b)
local notation "M" => W.centers row e k v b B b.ell
local notation "J" => readingLaw e S ρ (R ∘ M)



variable (p : RealFlow.Experiment C k v f i z b (assigned d w (!j)) (FrameLabel.direct d w (!j))
    (fun _ => 1) (initialKept d w k v) (RealFlow.receiver D F a) W.packed Ξ)

include D F in
set_option maxHeartbeats 150000 in
theorem packed_start (ha : a^2 = v.g) :
    (normalized hv hg m x y p).ψ 1 = Kept.psi x y e Z k v a :=
  lifted_start (X := RealFlow.receiver D F a) (W := W) (c := a)
    hv hg m x y p (receiver_start D F hv m ha)

end Six.EntranceReal.Stop
