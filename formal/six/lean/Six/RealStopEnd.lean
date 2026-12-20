import Six.RealStopFlow
import Six.RealStopJoint
import Six.RealStopKept
import Six.RealStopStart

/-! The two descriptions of the endpoint agree. The measured initial
word determines the kept powers. Matching the rescaled trial law to
the initial comparison law then supplies the stopping equality of
the entrance witness, including the pilot divergence. -/

noncomputable section
namespace Six.EntranceReal.Stop

open MeasureTheory ProbabilityTheory Letters.Channel Real Comparison Comparison.TwoRows
  PhasePrice HeatBlocks
open scoped RealInnerProductSpace

variable {ι κ Ω Λ : Type} [Fintype ι] [Fintype κ]
    [MeasurableSpace Ω] [MeasurableSpace Λ]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {η : Measure Λ} [IsProbabilityMeasure η]
    {n l r : ℕ} {P Q : Space n →ₗ[ℝ] Space n} (d : Planes.Decomposition P Q)
    (w : ℝ) (i : Bool) (k : Constants) (v : Reference) (f : Frame) (j : Row) (b : Heats)
    {δ c : ℝ} (hv : Valid v δ)
    (x y : Word n) (e₀ : OrthonormalBasis ι ℝ (Space n)) (z : ι → Bool × Bool)
    (e : OrthonormalBasis κ ℝ (Space n)) (row : κ → Option Bool)
    (σ : Space n ≃ᵐ (Space (MeanDegrade.count d w i) × Space l) × Space r)
    (β₀ S₀ : κ → ℝ) {X W : Λ → Space n}
    {U : Ω → Space (MeanDegrade.count d w i)} {L : Ω → Space l} {Y : Ω → Space r}

local notation "a" => MeanDegrade.count d w i
local notation "S" => RealFlow.extend row S₀ (fun _ => 2 * b.d)
local notation "R" => rootMap e (factors row k v b)
local notation "M" => RealFlow.signal row e k v b β₀ X W b.ell
local notation "J" => readingLaw e S η (R ∘ M)
local notation "H" => startLaw e₀ x y z k v c
local notation "A" => (Prod.fst ∘ Prod.fst ∘ σ)
local notation "B" => (Prod.snd ∘ Prod.fst ∘ σ)

include hv in
theorem flow_stop (hc : c^2 = v.g) (hk : ∀ j, row j = none → 0 < S₀ j)
    (hcount : JointCounts row f j) (hn : (a : ℝ) + l + r = n)
    (hu : Measurable U) (hl : Measurable L) (hy : Measurable Y) (hi : MemLp Y 2 μ)
    (hx : Measurable X) (hx' : MemLp X 2 η) (hw : Measurable W) (hw' : MemLp W 2 η)
    (hσ : (volume : Measure (Space n)).map σ = (volume.prod volume).prod volume)
    (h : ((J).map σ).map MeasurableEquiv.prodAssoc =
      MeanDegrade.initialLaw d w i k v b μ U L Y)
    (ha : a = (keptSet z true).card) (hl' : l = (keptSet z false).card)
    (hA : ∀ u, ‖(σ u).1.1‖^2 = ∑ t ∈ keptSet z true, ⟪e₀ t,u⟫^2)
    (hB : ∀ u, ‖(σ u).1.2‖^2 = ∑ t ∈ keptSet z false, ⟪e₀ t,u⟫^2)
    (h₁ : (J).map A = (H).map A) (h₂ : (J).map B = (H).map B)
    (o : Observation) :
    (MeanDegrade.initial d w i k v b μ U L Y o).ψ₀ =
      (RealFlow.curve row e η k v b β₀ S₀ X W (target k v b) b.ell - n -
        Kept.cross x y e₀ z v k.θ) +
        entropyShift k v f j b false + entropyShift k v f j b true := by
  obtain ⟨hi₁,he₁⟩ := kept_price e₀ x y z k v hv true hc A σ.measurable.fst.fst ha hA h₁
  obtain ⟨hi₂,he₂⟩ := kept_price e₀ x y z k v hv false hc B σ.measurable.fst.snd hl' hB h₂
  have he : pilotCross d w i k v σ J = Kept.cross x y e₀ z v k.θ :=
    congrArg₂ (· + ·) he₁ he₂
  let C := FineRotation.diag e (RealFlow.extend row β₀ (amp k v b b.ell))
  have hm : Measurable (M) := hx.add (C.continuous.measurable.comp hw)
  have hm' : MemLp (M) 2 η := hx'.add (hw'.continuousLinearMap_comp C)
  have hs : ∀ t, 0 < (S) t := RealFlow.extend_pos row hk (fun _ => noise_pos b)
  rw [joint_psi d w i k v b hv U L e σ hu hl hy hi hσ hn S hs
    ((R).continuous.measurable.comp hm) (hm'.continuousLinearMap_comp R) h hi₁ hi₂ o,he,
    flow_shift e row k v f j b hv S₀ η β₀ X W hk hcount]
  ring

end Six.EntranceReal.Stop
