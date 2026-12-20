import Six.OutputErrorCommon
import Six.OutputAxesCanonical

/-! # The predictor on the receiver's disclosed coordinates

Put the low reading and the second high reading back in pilot order.
Both the mean estimate and its squared error then have their original
trial laws, even though the receiver uses a different active basis.
-/

noncomputable section
namespace Six.OutputError.Pilot

open Letters Letters.Channel MeasureTheory ProbabilityTheory Smoothed Real PilotCharge
  Comparison LowAxes OutputSecond.Canonical
open scoped ENNReal ProbabilityTheory RealInnerProductSpace

variable {n b : ℕ} (x : Word n) (k : Constants) (F : Design x) (s : Labels x k F)
    {v : Reference} {i j : Row} (h : PilotCharge.Record x k F s v i j)
    (S : Finset (Fin F.dimK))

local notation "V" => Space (Fintype.card S)
local notation "A" => Space F.dimV
local notation "E" => Space F.dimK
local notation "e" => EuclideanSpace.basisFun (Fin F.dimK) ℝ
local notation "L" => LowAxes.split e S
local notation "G" => tagMean x k F s
local notation "M" => commonLaw x k F s h
local notation "μ" => sample x k F s h S b
local notation "δ" => stdGaussian E
local notation "η" => stdGaussian A
local notation "ν" => Measure.prod (Measure.prod (trials x k F s h (1-k.θ)) δ) η

variable (R : Space (Fintype.card S) ≃ₗᵢ[ℝ] Space b) (ξ : ℝ)

def rejoin (z : Side x F S b) := ((L).symm (z.1,R.symm z.2.1),z.2.2)

def receiver := predictor x k F s h S ξ ∘ rejoin x F S R

theorem rejoin_meas : Measurable (rejoin x F S R) :=
  ((L).symm.measurable.comp
    (measurable_fst.prodMk (R.symm.continuous.measurable.comp measurable_snd.fst))).prodMk
      measurable_snd.snd

theorem receiver_meas : Measurable (receiver x k F s h S R ξ) :=
  (predictor_meas x k F s h S ξ).comp (rejoin_meas x F S R)

local notation "u" => trialsRead x k F
local notation "r" => canonicalRead x F S R
local notation "C" => data x k F s S R (d v.g) ξ
local notation "P" => receiver x k F s h S R ξ
local notation "T" => label x F S b
local notation "O" => observation x k F s S v.g ξ

theorem rejoin_observation (z : Common x F) :
    rejoin x F S R (C (r z)) = O (u z) := by
  refine Prod.ext ?_ rfl
  change (L).symm _ = noisy x k F S v.g (u z).1
  apply (L).symm_apply_eq.mpr
  rw [noisy,split_add,split_noise]
  simp only [data,canonicalRead,cleanSide,loData,high,first,cleanHigh,hiData,
    trialsRead,scaleSample,terminal,SyncJoin.pilot,split_apply,map_add,map_smul,
    LinearIsometryEquiv.symm_apply_apply]
  exact Prod.ext (add_zero _).symm rfl

theorem receiver_lp : MemLp (P ∘ C) 2 μ := by
  have hc := OutputSecond.Canonical.data_meas x k F s h S R (d v.g) ξ
  have hm := (receiver_meas x k F s h S R ξ).comp hc
  have hp := canonical_read_law x k F s h S R
  unfold sample
  rw [← hp.map_eq,memLp_map_measure_iff hm.aestronglyMeasurable hp.measurable.aemeasurable]
  have he : (P ∘ C) ∘ r = (predictor x k F s h S ξ ∘ O) ∘ u := by
    funext z
    exact congrArg (predictor x k F s h S ξ) (rejoin_observation x k F s S R ξ (v := v) z)
  rw [he]
  exact (predictor_lp x k F s h S ξ).comp_measurePreserving (trials_read_law x k F s h)

theorem receiver_risk :
    (∫ z, ‖G (T z) - P (C z)‖^2 ∂μ) = pilotRisk x k F s h S ξ := by
  have hc := OutputSecond.Canonical.data_meas x k F s h S R (d v.g) ξ
  have hm := (receiver_meas x k F s h S R ξ).comp hc
  have hg := tagMean_meas x k F s h
  have h₀ := (((hg.comp (label_meas x F S b)).sub hm).norm.pow_const 2).aestronglyMeasurable
    («μ» := μ)
  have h₁ := (((hg.comp ((Pilot.tag_meas x F).comp measurable_fst)).sub
    ((predictor_meas x k F s h S ξ).comp (observation_meas x k F s h S v.g ξ))).norm.pow_const 2).aestronglyMeasurable («μ» := ν)
  refine Eq.trans ((canonical_read_law x k F s h S R).hasLaw.integral_comp h₀).symm ?_
  refine Eq.trans ?_ ((trials_read_law x k F s h).hasLaw.integral_comp h₁)
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  change ‖G (T (r z)) - predictor x k F s h S ξ (rejoin x F S R (C (r z)))‖^2 = _
  rw [rejoin_observation]
  rfl

end Six.OutputError.Pilot
