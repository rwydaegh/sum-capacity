import Six.EntranceRealObserve
import Six.EntranceRealActualMean
import Six.EntranceRealBundle
import Six.EntranceRealActive

/-! A physical draw of the posterior label, symbol and residual noise.
Only the label changes when the extra readings are added. Centering
uses the two original posterior means. -/

noncomputable section
namespace Six.EntranceReal.Measured.Bundle

open MeasureTheory ProbabilityTheory Letters Letters.Channel GaussianInputs Real
  Comparison Comparison.TwoRows FrameLabel FrameClean MeanDegrade DirectSim RealFlow
  HeatBlocks FineRotation HighShared
open scoped Classical RealInnerProductSpace

variable {n : ℕ} {k : Constants} {v : Reference} {t : Scales k v}
    {P Q : Space n →ₗ[ℝ] Space n} {x y : Word n}
    {d : Planes.Decomposition P Q} {w : ℝ} {j : Bool}
    {T : Table t x d w (!j)} {U : Table t y d w j}
    {F : U.PilotDraw} {a : ℝ} (h : Bundle T F a) (s : ℝ) (b : Heats) (u : ℝ)

local notation "A" => T.disclosure.experiment
local notation "B" => U.disclosure.experiment
local notation "I" => Frames.active d w (!j)
local notation "q" => Fintype.card (↥(I) ⊕ Fin 0)
local notation "l" => Fintype.card (bothLow d w)
local notation "W" => (T.disclosure.experiment.Ω × U.disclosure.experiment.Ω) × Space q
local notation "r" => Fintype.card (parts d w (!j))
local notation "G" => design d w (!j) x v
local notation "H" => design d w j y v
local notation "ν" => Measure.prod T.disclosure.experiment.law U.disclosure.experiment.law
local notation "μ" => Measure.prod ν (normal q k.θ)
local notation "γ" => stdGaussian (Space n)
local notation "C" => h.both.refinement.full
local notation "S" => FrameCleanRef.shared d w (!j)
local notation "J" => ResidualProject.order d w (!j)
local notation "L" => ResidualProject.project d w j

def point (z : W × Space n) :=
  ((seen h.first h.second F s z,Label.symbol T U z.1.1),(G).part z.2)

set_option maxHeartbeats 550000 in
theorem point_law (hs : s^2 = 1) : HasLaw (h.point s) (C).draw ((μ).prod γ) := by
  have hn := separate_law d w j x v s hs
  have hm := ((measurePreserving_prodAssoc μ (normal (q+l) 1) (stdGaussian (Space r))).symm
    MeasurableEquiv.prodAssoc).comp ((MeasurePreserving.id μ).prod hn)
  have he := Classes.Tagged.draw C (HighExtras.pair ν q (q+l) k.θ) h.both.joint
  exact (he.comp hm).hasLaw

variable (a) in
theorem signal_ident (z : Space (H).dimV) :
    Padding.signal (G).basis S J L a z =
      a • insertion d w (!j) (restriction d w j z) := by
  change a • Padding.pad (EuclideanSpace.basisFun (Fin r) ℝ) S J (L z) = _
  exact congrArg (a • ·) ((pad_eq d w (!j) (L z)).trans
    (congrArg (insertion d w (!j)) (restrict_eq d w j z)))

set_option maxHeartbeats 550000 in
theorem physical_draw :
    ∀ᵐ z ∂(μ).prod γ, (C).residual k v b u (h.point s z) =
      physicalResidual T U a b u z := by
  have hf : MeasurePreserving (fun z : W × Space n => z.1.1) ((μ).prod γ) ν :=
    measurePreserving_fst.comp measurePreserving_fst
  filter_upwards [hf.quasiMeasurePreserving.ae (h.first.center_joint h.second a)] with z hz
  change (original T U a).X (h.first.joint h.second z.1.1) (Label.symbol T U z.1.1) +
    rootMap (G).basis ((original T U a).S k v b u) ((G).part z.2) = _
  rw [hz,signal_ident]
  unfold physicalResidual
  refine congrArg₂ (· + ·) rfl ?_
  refine congrArg (fun V => rootMap (G).basis V ((G).part z.2)) ?_
  funext i
  apply congrArg (variance k v b u)
  exact decide_eq_decide.mpr Iff.rfl

theorem count (f : Frame) (z : Row) (hf : f.nE = Frames.nE d w)
    (hz : z.n = ((if !j then Frames.n₁ d w else Frames.n₂ d w : ℕ) : ℝ)) (m : Bool) :
    ((Finset.univ.filter (fun i => (C).row i = m)).card : ℝ) = length f z m := by
  have he := Stop.assigned_card d w (!j) m
  rw [Measured.active,Finset.card_map] at he
  change ((Finset.univ.filter (fun i => decide (i ∈ S) = m)).card : ℝ) = _
  rw [he]
  cases m
  · exact hz.symm
  · exact hf.symm

end Six.EntranceReal.Measured.Bundle
