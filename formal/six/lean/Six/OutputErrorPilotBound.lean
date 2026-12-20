import Six.OutputErrorProfiles
import Six.OutputErrorWord
import Six.OutputErrorBridge
import Six.OutputErrorChange
import Six.SyncJoinPilot

/-! # The prediction estimate under the pilot law of the word

The interval at the noisier disclosure differs from the original one
by at most d times the conditional relative Fisher energy of the
private pilot. The only score needed for the estimate is that of the
first, more informative mean reading.
-/

noncomputable section
namespace Six.OutputError.Pilot

open Letters Letters.Channel MeasureTheory ProbabilityTheory Real PilotCharge
  Comparison FineRotation Six.OutputError.Gaussian
open scoped ENNReal ProbabilityTheory RealInnerProductSpace

variable {n : ℕ} (x : Word n) (k : Constants) (F : Design x) (s : Labels x k F)
    {v : Reference} {i j : Row} (h : PilotCharge.Record x k F s v i j)
    (S : Finset (Fin F.dimK))

local notation "U" => Space (Fintype.card (Sᶜ : Finset (Fin F.dimK)))
local notation "V" => Space (Fintype.card S)
local notation "A" => Space F.dimV
local notation "e" => EuclideanSpace.basisFun (Fin F.dimK) ℝ
local notation "ρ" => SyncJoin.source x k F s h
local notation "P" => SyncJoin.pilot x k F
local notation "Y" => tagMean x k F s
local notation "τ" => (1-k.θ)
local notation "η" => stdGaussian U
local notation "γ" => stdGaussian A

def stateTag (z : SyncJoin.Source x F) : Tag x F := (z.1,z.2.1)

local notation "Z" => stateTag x F
local notation "μ" => Measure.prod ρ η
local notation "T" => ((stateTag x F) ∘ (@Prod.fst (SyncJoin.Source x F) U))
local notation "L" => loData e S P τ
local notation "H" => hiData e S P

def coarseScore (p w : ℝ) :=
  letI : Nonempty (Fin F.count) := Six.Label.nonempty_of_law (prior x k F 0)
  Gaussian.score ((μ).prod γ) (extraLabel L T Y w) (H ∘ Prod.fst) p τ

theorem stateTag_meas : Measurable Z := measurable_fst.prodMk measurable_snd.fst

theorem high_meas : Measurable H :=
  (FrameLabel.project e S).continuous_of_finiteDimensional.measurable.comp
    ((SyncJoin.pilot_meas x k F).comp measurable_fst)

theorem low_meas : Measurable L :=
  ((FrameLabel.project e Sᶜ).continuous_of_finiteDimensional.measurable.comp
    ((SyncJoin.pilot_meas x k F).comp measurable_fst)).add (measurable_snd.const_smul (√τ))

theorem high_lp : MemLp H 2 μ :=
  ((SyncJoin.pilot_lp x k F s h).comp_fst η).continuousLinearMap_comp
    (FrameLabel.project e S).toContinuousLinearMap

theorem pilot_profile {w : ℝ} (ht : k.θ < 1) (hw : 0 < w) :
    pilotInfo x k F s h w = Gaussian.side F.basis μ L T Y H τ w := by
  rw [clean_information]
  have hu := clean_profile e S F.basis ρ (SyncJoin.pilot_meas x k F) (stateTag_meas x F)
    (tagMean_meas x k F s h) (MeanDegrade.tagMean_bound x k F s)
    (sub_pos.mpr ht) hw
  unfold Gaussian.side
  unfold profile at hu
  have hz : PilotCharge.terminal x k F = combined P := rfl
  have hj : Prod.fst ∘ retained x F = Z ∘ Prod.fst := rfl
  rw [hz,hj]
  exact hu

theorem noisy_profile {w : ℝ} (hg : 0 < v.g) (ht : k.θ < 1) (hw : 0 < w) :
    information x k F s h S w = Gaussian.side F.basis μ L T Y H (τ+d v.g) w :=
  by
    have hu := later_profile e S F.basis ρ (SyncJoin.pilot_meas x k F) (stateTag_meas x F)
      (tagMean_meas x k F s h) (MeanDegrade.tagMean_bound x k F s)
      (sub_pos.mpr ht) (d_pos hg) hw
    unfold Gaussian.side information
    unfold profile at hu
    have hz : noisy x k F S v.g = later e S P (d v.g) := rfl
    have hj : tag x F = fun z => Z z.1.1 := rfl
    rw [hz,hj]
    exact hu

set_option maxHeartbeats 600000 in
theorem pilot_bound {ξ K p : ℝ} (hp : 0 ≤ p) (hg : 0 < v.g) (hθ : 0 < k.θ)
    (ht : k.θ < 1) (hξ : 0 < ξ) (hξ' : ξ < 1) (hx : v.g*v.r ≤ ξ/8)
    (hJ : i.J = bU x k F s 1 - bU x k F s (1+ξ))
    (hD : i.D₁ = ∫ y, deviation x k F s 1 y ∂PilotCharge.law x k F)
    (hres : i.D₁ ≤ k.res * Comparison.residual v i j)
    (hK : 0 ≤ K) (hscore : coarseScore x k F s h S p (1+ξ/4) ≤ K * M v i j) :
    pilotRisk x k F s h S ξ ≤ meanRate ξ k.res K * (1+d v.g) * M v i j := by
  let : Nonempty (Fin F.count) := Six.Label.nonempty_of_law (prior x k F 0)
  refine risk_bound x k F s h S hg hθ hξ hξ' hx hJ hD hres hK hscore ?_
  have hw : 0 < 1+ξ/4 := by positivity
  have hu : 0 < 1+3*ξ/4 := by positivity
  rw [noisy_profile x k F s h S hg ht hw,noisy_profile x k F s h S hg ht hu,
    pilot_profile x k F s h S ht hw,pilot_profile x k F s h S ht hu]
  let b := EuclideanSpace.basisFun (Fin (Fintype.card S)) ℝ
  have hd := d_pos hg
  have hm := interval_change F.basis b μ (low_meas x k F S)
    ((stateTag_meas x F).comp measurable_fst) (tagMean_meas x k F s h)
    (high_meas x k F S) (MeanDegrade.tagMean_bound x k F s) (high_lp x k F s h S)
    hp (sub_pos.mpr ht) (le_add_of_nonneg_right hd.le) hw hu
  rw [add_sub_cancel_left] at hm
  exact hm

end Six.OutputError.Pilot
