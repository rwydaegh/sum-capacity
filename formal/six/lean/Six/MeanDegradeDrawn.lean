import Six.MeanDegradeSlots
import Six.MeanDegradeFinal

/-! The statistics and joint laws extracted from the transport plan.
The source is indexed by the receiver, so its physical pilot is split
into the receiver's active axes and the common low axes. -/

noncomputable section
namespace Six.MeanDegrade

open MeasureTheory ProbabilityTheory Letters.Channel GaussianInputs Real
  Comparison FrameBridge Frames FrameLabel SyncJoin
open scoped ENNReal Classical

variable {n : ℕ} {P Q : Space n →ₗ[ℝ] Space n} (d : Planes.Decomposition P Q)
    (w : ℝ) (j : Bool) (k : Constants) (v : Reference) (b : Heats) (z : Row)

abbrev highSize := Fintype.card (parts d w j)
abbrev lowSize := Fintype.card (bothLow d w)

def pilotNoise := (normal (lowSize d w) (v.g*(1-k.θ))).prod
  (HeatBlocks.gaussian (axes (count d w j)) (fun i => v.g+increment d w j k v b i))

instance pilotNoise_prob : IsProbabilityMeasure (pilotNoise d w j k v b) := by
  unfold pilotNoise
  infer_instance

local notation "p" => pilotSize d w j
local notation "m" => highSize d w j
local notation "l" => lowSize d w
local notation "a" => count d w j
local notation "g" => noises d w j k v b

structure Drawn {r : ℕ} (η₀ : Measure (Space r)) {Ξ : Type} [MeasurableSpace Ξ]
    (ν : Measure Ξ) (s : Setup p m) (Z : Ξ → Space (p+m)) where
  N : Ξ → Space p
  B : Ξ → Space a × Space l
  W : Ξ → Space m
  R : Ξ → Space l × Space a
  reindex : Space m ≃ₗᵢ[ℝ] Space r
  meas : Measurable Z
  noise_meas : Measurable N
  bare_meas : Measurable B
  high_meas : Measurable W
  lp : MemLp Z 2 ν
  bare_lp : MemLp B 2 ν
  center : ∫ ω, Z ω ∂ν = 0
  high : ∀ ω, √s.q • sndMap p m (Z ω) = W ω
  low : ∀ ω, split (slots d w j) (s.displacement (Z ω)+N ω) = B ω + (R ω).swap
  fresh : MeasurePreserving (fun ω => ((B ω,W ω),R ω)) ν
    ((ν.map (fun ω => (B ω,W ω))).prod (pilotNoise d w j k v b))
  product : ν.map (fun ω => (sndMap p m (Z ω),N ω)) =
    (ν.map (sndMap p m ∘ Z)).prod (HeatBlocks.gaussian (axes p) g)
  marginal : MeasurePreserving (reindex ∘ sndMap p m ∘ Z) ν (highWord η₀ b)
  power : s.power ν Z ≤ v.g*z.T+z.EL

def covarianceOnly (x : ℝ) : Observation :=
  ⟨0,0,0,0,0,0,0,x,0,0,0,0,0,0,0,0⟩

end Six.MeanDegrade
