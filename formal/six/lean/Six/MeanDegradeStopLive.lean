import Six.MeanDegradeUnscale
import Six.MeanDegradeReal
import Six.MeanDegradeStop
import Six.MeanDegradeStopAxes
import Six.MeanDegradeObserve
import Six.MeanDegradeSign

/-! The flow endpoint only needs to match the unheated joint centers.
Both Gaussian partners and all three independent increments are
eliminated from that matching condition. -/

noncomputable section
namespace Six.MeanDegrade

open MeasureTheory ProbabilityTheory Letters.Channel GaussianInputs Real
  Comparison FrameBridge Frames FrameLabel FrameClean CrossWeak
  TerminalRows HeatBlocks SyncJoin EntranceReal.Stop
open scoped ENNReal Classical

variable {n : ℕ} {k : Constants} {v : Reference} {t : Scales k v}
    {P Q : Space n →ₗ[ℝ] Space n} {x : Word n}
    {d : Planes.Decomposition P Q} {w : ℝ} {j : Bool}
    {T : Table t x d w j} (D : T.PilotDraw) (b : Heats)
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (F : Ω → Space (pilotSize d w (!j) + highSize d w (!j)))
    (c₀ : ℝ) {i z : Row} {f : Frame}

local notation "e" => T.disclosure.experiment
local notation "a" => dA k v b
local notation "c" => dE v b
local notation "m" => highSize d w (!j)
local notation "dimP" => pilotSize d w (!j)
local notation "l" => Fintype.card (lowSet x d w j v)
local notation "h" => Fintype.card (DirectSim.weak d w j)
local notation "X" => T.originalX D.ξ a c
local notation "U" => T.originalU D.ξ
local notation "P₀" => T.originalPair D.ξ a c
local notation "S" => slots d w (!j)
local notation "Ξ₀" => CostLow.Sample T.OriginalPoint l h
local notation "G" => normal m b.d

def signedTrial (z : Ω × (e).Ω) := staticMap S m (F z.1) + c₀ • opposite D b z.2

theorem signedTrial_meas (hf : Measurable F) : Measurable (signedTrial D b F c₀) :=
  (((staticMap S m).continuous.measurable.comp hf).comp measurable_fst).add
    (((opposite_meas D b).comp measurable_snd).const_smul c₀)

def trialHigh (u : Ω × Ξ₀) := sndMap dimP m (F u.1) + c₀ • (P₀ u.2.1.1.1).2
def trialNoise (T : Table t x d w j) (u : Ω × CostLow.Sample T.OriginalPoint l h) :=
  c₀ • u.2.1.1.2.1.2

local notation "A₀" => beforePair S (r := m) F (signed c₀ (basePilot D))
local notation "Y₀" => trialHigh D b F c₀
local notation "N₀" => trialNoise (Ω := Ω) c₀ T
local notation "W" => alongside (p := dimP) F (signed c₀ (baseHigh D b))

omit [MeasurableSpace Ω] in
theorem trial_add : W = Y₀ + N₀ := by
  funext u
  change sndMap dimP m (F u.1) + c₀ • ((P₀ u.2.1.1.1).2 + u.2.1.1.2.1.2) = _
  rw [smul_add,← add_assoc]
  rfl

variable (J : CostLow.Joined (T.originalBase b)
  (T.originalX D.ξ (dA k v b) (dE v b)) (T.originalU D.ξ)
  (v.t + WeakNoise.variance k v b) (1+v.p) (TerminalRows.allowance v k f z i))

set_option maxHeartbeats 650000 in
theorem trial_joint (hsgn : c₀^2 = 1) (hf : Measurable F) :
    MeasurePreserving (fun u => ((A₀ u,Y₀ u),N₀ u)) (μ.prod J.law)
      (((μ.prod (e).law).map (signedTrial D b F c₀)).prod G) := by
  let K := gaussian (DirectSim.basis h) (DirectSim.weakHeat d w j v k b)
  let L := normal l (1-k.θ)
  have he : MeasurePreserving (fun z => z.1.2) ((K.prod G).prod L) G :=
    measurePreserving_snd.comp measurePreserving_fst
  have hp := ((MeasurePreserving.id (e).law).prod he).comp J.original
  have ht := ((measurePreserving_prodAssoc μ (e).law G).symm MeasurableEquiv.prodAssoc).comp
    ((MeasurePreserving.id μ).prod hp)
  have hh := (((signedTrial_meas D b F c₀ hf).measurePreserving (μ.prod (e).law)).prod
    (flip_normal c₀ hsgn m b.d)).comp ht
  exact hh

variable {Λ : Type} [MeasurableSpace Λ] {η : Measure Λ} [IsProbabilityMeasure η]
    {M : Λ → Space n} (y : Word n)
    (σ : Space n ≃ᵐ (Space (count d w (!j)) × Space (lowSize d w)) × Space (highSize d w (!j)))
    (Q₀ : d.Index → ℝ)

set_option maxHeartbeats 550000 in
theorem trial_stop (hsgn : c₀^2 = 1) (hf : Measurable F) (hm : Measurable M)
    (he : ⇑σ = stopAxes d w (!j) y v)
    (ha : ∀ j', Q₀ (pilotSlot d w (!j) j').val = v.g)
    (hl : ∀ j', Q₀ (commonSlot d w (!j) j').val = v.g*(1-k.θ))
    (hr : ∀ j' ∈ parts d w (!j), Q₀ j' = 2*b.d)
    (hmatch : η.map (σ ∘ M) = (μ.prod (e).law).map (signedTrial D b F c₀)) :
    ((readingLaw (FrameLabel.direct d w (!j)) Q₀ η M).map σ).map MeasurableEquiv.prodAssoc =
      initialLaw d w (!j) k v b (μ.prod J.law) (Prod.fst ∘ A₀) (Prod.snd ∘ A₀) W := by
  have hh := trial_joint (μ := μ) D b F c₀ J hsgn hf
  rw [← hmatch] at hh
  rw [trial_add]
  exact scaled_stop d w (!j) k v b (FrameLabel.direct d w (!j)) Q₀ σ (A := Prod.fst ∘ A₀) (L := Prod.snd ∘ A₀) (Y := Y₀)
    (N := N₀) hm (by rw [he]; exact stop_add d w (!j) y v)
    (by rw [he]; exact stop_noise d w (!j) y k v b Q₀ ha hl hr) hh

end Six.MeanDegrade
