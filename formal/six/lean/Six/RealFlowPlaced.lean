import Six.RealFlowInsert
import Six.MeanDegradeInput
import Six.RealFlowAlign
import Six.EntranceRealPlaced

/-! Apply the common-law calculation and orthogonality identity
to the finite posterior placement on the full physical draw. -/
noncomputable section
namespace Six.EntranceReal.RealFlow

open MeasureTheory ProbabilityTheory Letters.Channel GaussianInputs Real Finset
  Comparison Comparison.TwoRows FrameLabel FrameClean MeanDegrade SyncJoin
open scoped Classical RealInnerProductSpace

variable {n : ℕ} {k : Constants} {v : Reference} {t : Scales k v}
    {P Q : Space n →ₗ[ℝ] Space n} {x y : Word n}
    {d : Planes.Decomposition P Q} {w : ℝ} {j : Bool}
    {T : Table t x d w (!j)} {U : Table t y d w j}
    {ι Λ : Type} [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [MeasurableSpace Λ]

local notation "I₀" => Frames.active d w (!j)
local notation "q" => Fintype.card (↥(I₀) ⊕ Fin 0)
local notation "r" => Fintype.card (parts d w (!j))
local notation "W" => (T.disclosure.experiment.Ω × U.disclosure.experiment.Ω) × Space q
local notation "G" => design d w (!j) x v
local notation "E" => FrameLabel.direct d w (!j)
local notation "R" => Stop.assigned d w (!j)

variable (c : Classes ι (Fin (Fintype.card (parts d w (!j)))) (Space (Fintype.card (parts d w (!j)))) Λ)
    (D : T.PilotDraw) (F : U.PilotDraw) (a : ℝ) (b : Heats) (s : ℝ)
    {i z : Row} (h : PilotCharge.Record x k (design d w (!j) x v) T.s v i z)

local notation "L" => frameScale x d w (!j) v k b
local notation "J" => MeanDegrade.input x k G T.s L
local notation "Y" => replacement F b J s x (input_meas x k G T.s h L) (input_lp x k G T.s h L)

local notation "K₀" => parts d w (!j)
local notation "A" => T.disclosure.experiment
local notation "B" => U.disclosure.experiment
local notation "μ" => Measure.prod (Measure.prod T.disclosure.experiment.law U.disclosure.experiment.law)
  (normal q k.θ)
local notation "γ" => stdGaussian (Space n)
local notation "ρ" => Measure.prod (source x k G T.s h) U.disclosure.experiment.law
local notation "S" => FrameCleanRef.shared d w (!j)

variable (u : ℝ) (p : Measured.Placed c D F a b u)

local notation "Y₀" => Input.centers Y R E k v b (fun _ => 1) u
local notation "H" => extend R (kept d w k v) (target k v b u)

set_option maxHeartbeats 1400000 in
theorem placed_orthogonal (hb : c.e = EuclideanSpace.basisFun (Fin r) ℝ)
    (hc : ∀ j₀ : Fin r, (∫ z, (a * freshHigh F (z.1.1.2,z.1.2) j₀) *
      (Measured.physicalResidual T U a b u z) j₀ ∂(μ).prod γ) = 0) (l : Bool) :
    (∑ j₀ ∈ univ.filter (fun j₀ => (R) j₀ = some l),
      ∫ w, ⟪E j₀,movingWord T F a w.1⟫ * p.p.Z.val j₀ w ∂(μ).prod γ) = 0 := by
  rw [p.p.sum]
  refine sum_eq_zero fun j₀ _ => ?_
  refine Eq.trans ?_ (hc j₀)
  refine integral_congr_ae ?_
  filter_upwards [p.residual] with z hz
  rw [p.p.Z_val,hz,hb,p.axis,movingWord,real_inner_smul_right]
  have hi := inner_insert d w (!j) j₀ (freshHigh F (z.1.1.2,z.1.2))
  rw [show ⟪E (Measured.axis d w (!j) j₀),
    insertHigh d w (!j) (freshHigh F (z.1.1.2,z.1.2))⟫ = _ from hi]
  erw [EuclideanSpace.basisFun_inner]

set_option maxHeartbeats 1500000 in
def placed_alignment
    (hlaw : ((μ).prod γ).map (fun zz => (Measured.shift D F a b u zz,movingWord T F a zz.1)) =
      ((ρ).prod γ).map (trialInfo E K₀ H Y₀ (activePart R E ∘ (Y).Q)))
    (hb : c.e = EuclideanSpace.basisFun (Fin r) ℝ) (hr : c.row = fun i => decide (i ∈ S)) :
    Alignment (K := K₀) p.p H ρ Y₀ (Y).Q where
  I := insertHigh d w (!j)
  g := p.g
  mg := p.mg
  mq := p.mq
  reference := by
    have he : c.reference k v b u =
        fun i => (H) ((Fintype.equivFin K₀).symm i).val := by
      funext i
      unfold Classes.reference Classes.Q Classes.S
      rw [hr,target_eq]
      change _ = (H) (Measured.axis d w (!j) i)
      rw [extend,Measured.assigned_axis]
    rw [hb,he]
    rfl
  active := by rw [p.axis]; exact Measured.axis_mem d w (!j)
  insert := by
    intro i z
    rw [p.axis,hb,EuclideanSpace.basisFun_inner]
    exact inner_insert d w (!j) i z
  kept := insert_kept d w (!j)
  split := restore_active d w (!j)
  observed := p.observed
  law := by
    refine Eq.trans (Measure.map_congr ?_) hlaw
    filter_upwards [p.shift] with z hz
    exact Prod.ext hz rfl

end Six.EntranceReal.RealFlow
