import Six.DirectSimCanonical
import Six.DirectSimOriginalLow
import Six.DirectSimInvariant
import Six.HighEnd

/-! The minimum and the terminal partner can both use the same physical
pilot law. In particular, different ambient completions of the own
pilot have identical original endpoint laws. -/

noncomputable section
namespace Six.FrameClean.Table

open MeasureTheory ProbabilityTheory Letters.Channel GaussianInputs Comparison
  FrameBridge FrameLabel PilotCharge Frames AngleBridge AngleGeometry DirectSim HighShared CrossWeak
open scoped ENNReal ProbabilityTheory Classical RealInnerProductSpace

variable {n : ℕ} {k : Constants} {v : Reference} {t : Scales k v}
    {P Q : Space n →ₗ[ℝ] Space n} {x : Word n}
    {d : Planes.Decomposition P Q} {w : ℝ} {j : Bool}
    (T : Table t x d w j)

local notation "F" => design d w j x v
local notation "e" => T.disclosure.experiment
local notation "m" => Fintype.card (parts d w (!j))

variable {i z : Row} (h : PilotCharge.Record x k (design d w j x v) T.s v i z)
    (ξ : T.disclosure.experiment.Ω → Space n) (b : Heats)
    {R : T.disclosure.experiment.Ω → unitInterval} {δ : ℝ}

local notation "a" => dA k v b
local notation "c" => dE v b

theorem original_invariant (ξ' : (e).Ω → Space n)
    (hh : ∀ ω i, ⟪highAxis d w j i,ξ ω⟫ = ⟪highAxis d w j i,ξ' ω⟫) :
    T.originalLaw ξ a c b = T.originalLaw ξ' a c b := by
  have he : T.originalPair ξ a c = T.originalPair ξ' a c := by
    funext ω
    have hu := private_invariant d w j a (hh ω)
    simp only [originalPair,pilotWord,map_add,map_smul,hu]
  rw [originalLaw,originalLaw,he]

theorem firstLaw_eq (hv : Valid v δ)
    (hz : MeasurePreserving (fun ω => ((e).msg ω,ξ ω,R ω)) (e).law
      (x.p.dist.prod ((stdGaussian (Space n)).prod volume)))
    (hs : T.meanFromPilot ξ R) :
    T.firstLaw h ξ b = T.originalLaw ξ a c b :=
  T.endpoint_original ξ a c b h hv hz hs

theorem firstLaw_snd (hv : Valid v δ)
    (hz : MeasurePreserving (fun ω => ((e).msg ω,ξ ω,R ω)) (e).law
      (x.p.dist.prod ((stdGaussian (Space n)).prod volume)))
    (hs : T.meanFromPilot ξ R) :
    (T.firstLaw h ξ b).snd =
      (((e).law.map (fun ω => highSignal d w j a 0 (T.pilotWord ξ ω) +
        warmNoise d w j c (T.directMean ω))).prod (normal m b.d)).map (fun z => z.1 + z.2) := by
  rw [T.firstLaw_eq h ξ b hv hz hs]
  exact T.original_snd ξ a c b hz.measurable.snd.fst

theorem originalX_law (hz : Measurable ξ) :
    (T.originalBase b).map (T.originalX ξ a c) = T.originalLaw ξ a c b := by
  let L := HeatBlocks.gaussian (DirectSim.basis (Fintype.card (weak d w j)))
    (weakHeat d w j v k b)
  let N := L.prod (normal m b.d)
  let R := normal (Fintype.card (TerminalRows.lowSet x d w j v)) (1-k.θ)
  have he := (T.original_meas ξ a c hz).measurePreserving (e).law
  have hp := he.prod (measurePreserving_fst (μ := N) (ν := R))
  unfold originalLaw
  change _ = (((e).law.map _).prod N).map _
  erw [← hp.map_eq,Measure.map_map (measurable_fst.add measurable_snd) hp.measurable]
  rfl

theorem originalX_firstLaw (hv : Valid v δ)
    (hz : MeasurePreserving (fun ω => ((e).msg ω,ξ ω,R ω)) (e).law
      (x.p.dist.prod ((stdGaussian (Space n)).prod volume)))
    (hs : T.meanFromPilot ξ R) :
    (T.originalBase b).map (T.originalX ξ a c) = T.firstLaw h ξ b :=
  (T.originalX_law ξ b hz.measurable.snd.fst).trans (T.firstLaw_eq h ξ b hv hz hs).symm

end Six.FrameClean.Table
