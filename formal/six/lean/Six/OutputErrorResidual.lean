import Six.OutputErrorAxis
import Six.MeanDegradeInfo
import Six.HotPilot
import Six.PilotDeviation
import Six.FrameCleanRef
import Six.OutputAxesRest

/-! # The private residual under the actual posterior table

Subtracting the recorded conditional mean gives zero mean and the
exact private part of the within-class variance.
-/

noncomputable section
namespace Six.OutputError.Pilot

open Letters Letters.Channel Letters.Entropy MeasureTheory ProbabilityTheory Smoothed Real
  PilotCharge Comparison Finset
open scoped ENNReal ProbabilityTheory RealInnerProductSpace

variable {n m : ℕ} (x : Word n) (k : Constants) (F : Design x) (s : Labels x k F)
    {v : Reference} {i j : Row} (h : PilotCharge.Record x k F s v i j)

local notation "A" => Space F.dimV
local notation "C" => Tag x F × Fin F.count
local notation "ρ" => hotJoint x k F s h
local notation "L" => postKernel x k F s h
local notation "G" => tagMean x k F s

def errorLetter (z : C) := F.symbol z.2 - G z.1

include h in
theorem letter_meas : Measurable (errorLetter x k F s) :=
  ((measurable_of_finite F.symbol).comp measurable_snd).sub
    ((tagMean_meas x k F s h).comp measurable_fst)

theorem letter_lp : MemLp (errorLetter x k F s) 2 ρ := by
  have hs : MemLp (F.symbol ∘ Prod.snd) 2 ρ :=
    MemLp.of_bound ((measurable_of_finite F.symbol).comp measurable_snd).aestronglyMeasurable
      ‖F.symbol‖ (ae_of_all _ fun z => norm_le_pi_norm F.symbol z.2)
  have hg : MemLp (G ∘ Prod.fst) 2 ρ :=
    MemLp.of_bound ((tagMean_meas x k F s h).comp measurable_fst).aestronglyMeasurable
      ‖F.symbol‖ (ae_of_all _ fun z => MeanDegrade.tagMean_bound x k F s z.1)
  exact hs.sub hg

theorem letter_centered : (∫ z, errorLetter x k F s z ∂ρ) = 0 := by
  have hi := (letter_lp x k F s h).integrable (by norm_num)
  unfold hotJoint at hi ⊢
  rw [Measure.integral_compProd hi]
  refine Eq.trans (integral_congr_ae (ae_of_all _ fun z => ?_)) (integral_zero (Tag x F) A)
  change (∫ b, errorLetter x k F s (z,b) ∂L z) = 0
  rw [postKernel_eq]
  change (∫ b, F.symbol b - G z ∂((s z.1).post z.2).dist) = 0
  rw [integral_sub (show Integrable F.symbol ((s z.1).post z.2).dist from Integrable.of_finite)
    (integrable_const (G z)),Law.integral_dist,
    integral_const,probReal_univ,one_smul]
  exact sub_self _

variable (R : Space F.dimV →ₗ[ℝ] Space m) (S : Finset (Fin F.dimV))

theorem letter_cost (hr : ∀ z, ‖R z‖^2 = ∑ i ∈ S, ⟪F.basis i,z⟫^2) :
    (∫ z, ‖R (errorLetter x k F s z)‖^2 ∂ρ) =
      ∫ y, partEnergy x k F s S y ∂PilotCharge.law x k F := by
  let f (z : C) := ‖R (errorLetter x k F s z)‖^2
  have hi : Integrable f ρ :=
    ((letter_lp x k F s h).continuousLinearMap_comp R.toContinuousLinearMap).norm.integrable_sq
  unfold hotJoint at hi ⊢
  have hu := ((Measure.integrable_compProd_iff hi.aestronglyMeasurable).mp hi).2
  have hh : Integrable (fun z => ∫ l, f (z,l) ∂L z)
      (PilotCharge.law x k F ⊗ₘ weights x k F s h) := by
    simpa only [f,Real.norm_of_nonneg (sq_nonneg _)] using hu
  change (∫ z, f z ∂_) = _
  rw [Measure.integral_compProd hi,Measure.integral_compProd hh]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  change (∫ a, ∫ l, f ((y,a),l) ∂L (y,a) ∂weights x k F s h y) = partEnergy x k F s S y
  rw [weights_eq,Law.integral_dist,partEnergy]
  refine sum_congr rfl fun a _ => ?_
  rw [postKernel_eq,Law.integral_dist,smul_eq_mul]
  simp only [f,hr,errorLetter,tagMean,HeatBlocks.energy,Letters.ShiftLaw.center,
    smul_eq_mul,Finset.mul_sum]
  rw [Finset.sum_comm]

end Six.OutputError.Pilot
