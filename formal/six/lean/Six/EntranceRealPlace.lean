import Six.EntranceRealPlaced
import Six.EntranceRealPoint
import Six.EntranceRealPhysical
import Six.EntranceRealChannel

/-! Placement of the entire physical receiver at every heat, using
the same two posterior kernels and the same two extra readings. -/

noncomputable section
namespace Six.EntranceReal.Measured.Bundle

open MeasureTheory ProbabilityTheory Letters.Channel GaussianInputs Real
  Comparison Comparison.TwoRows FrameLabel FrameClean MeanDegrade DirectSim RealFlow
  HeatBlocks FineRotation
open scoped Classical RealInnerProductSpace

variable {n : ℕ} {k : Constants} {v : Reference} {t : Scales k v}
    {P Q : Space n →ₗ[ℝ] Space n} {x y : Word n}
    {d : Planes.Decomposition P Q} {w : ℝ} {j : Bool}
    {T : Table t x d w (!j)} {U : Table t y d w j}
    {F : U.PilotDraw} {a : ℝ} (h : Bundle T F a) (D : T.PilotDraw) (b : Heats) (u s : ℝ)

local notation "I" => Frames.active d w (!j)
local notation "q" => Fintype.card (↥(I) ⊕ Fin 0)
local notation "r" => Fintype.card (parts d w (!j))
local notation "μ" => Measure.prod (Measure.prod T.disclosure.experiment.law U.disclosure.experiment.law)
  (normal q k.θ)
local notation "γ" => stdGaussian (Space n)
local notation "E" => FrameLabel.direct d w (!j)
local notation "R" => Stop.assigned d w (!j)
local notation "S" => extend R (MeanDegrade.kept d w k v) (variance k v b u)
local notation "C" => h.both.refinement.full
local notation "Y" => RealFlow.receiver D F a
local notation "X" => RealFlow.Input.centers Y R E k v b (fun _ => 1) u
local notation "J" => axis d w (!j)

theorem noise_part (i : Fin r) :
    ∀ᵐ z ∂(μ).prod γ, (√(S (J i)))⁻¹ * ⟪E (J i),z.2⟫ =
      (√((C).S k v b u i))⁻¹ * ⟪(C).e i,(h.point s z).2⟫ := by
  refine ae_of_all _ fun z => ?_
  rw [heat_axis]
  refine congrArg₂ (· * ·) ?_ (part_noise d w (!j) x v z.2 i)
  apply congrArg (fun t => (√(variance k v b u t))⁻¹)
  exact decide_eq_decide.mpr Iff.rfl

theorem signal_point :
    ∀ᵐ z ∂(μ).prod γ, RealFlow.output E S X z =
      shift D F a b u z + insertHigh d w (!j) ((C).residual k v b u (h.point s z)) := by
  filter_upwards [h.physical_draw s b u] with z hz
  rw [hz]
  exact physical_output D F a b u z

set_option maxHeartbeats 850000 in
theorem place (ha : a = s * √v.g) (hs : s^2 = 1) (hS : ∀ t, 0 < S t) :
    Nonempty (Placed C D F a b u) := by
  obtain ⟨p,g,hp,hz,mg,mq,hout,hshift⟩ :=
    (C).channel k v b u R E μ S ((Y).lp R E k v b (fun _ => 1) u)
      (movingWord_lp T F a) J (active d w (!j)) (h.point s) (h.point_law s hs)
      (insertHigh d w (!j)) (h.noise_part b u s)
      (moving_known h.first h.second F s a) (shift D F a b u)
      (shift_known h.first h.second D F s a b u ha hs) hS (h.signal_point D b u s)
  refine ⟨⟨p,g,hp,mg,mq,hout,hshift,?_⟩⟩
  rw [hz]
  exact h.physical_draw s b u

theorem placed (ha : a = s * √v.g) (hs : s^2 = 1)
    (m : Smoothing k b) {δ : ℝ} (hv : Valid v δ) (hg : 5*v.g ≤ b.η₀)
    (hu : u ∈ Set.Icc b.ell 1) : Nonempty (Placed C D F a b u) := by
  refine h.place D b u s ha hs (extend_pos R ?_ (variance_pos k v b m hv hg hu))
  intro t _
  unfold MeanDegrade.kept
  split
  · exact (initial_bounds k v b m hv false).1
  · exact hv.hg

end Six.EntranceReal.Measured.Bundle
