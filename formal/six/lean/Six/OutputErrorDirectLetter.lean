import Six.OutputErrorResidual
import Six.OutputErrorOrient
import Six.OutputSecondDraw
import Six.OutputAxesRest

/-! # The translated private letter on the direct table

The residual in the active axes has zero average, including for
a non-injective finite code. Its energy after division by the
signed cross gain is exactly the recorded private energy over g.
-/

noncomputable section
namespace Six.OutputError.Reading

open Letters Letters.Channel MeasureTheory ProbabilityTheory Smoothed Real
  PilotCharge Comparison Finset OutputSecond FrameLabel Frames
open scoped ENNReal ProbabilityTheory RealInnerProductSpace Classical

variable {n : ℕ} (x : Word n) {P Q : Space n →ₗ[ℝ] Space n}
    (d₀ : Planes.Decomposition P Q) (w : ℝ) (r : Bool) (v : Reference) (k : Constants)
    (s : Labels x k (design d₀ w (!r) x v))
    {i j : Row} (t : PilotCharge.Record x k (design d₀ w (!r) x v) s v i j)

local notation "F" => design d₀ w (!r) x v
local notation "b" => MeanDegrade.count d₀ w r
local notation "a₀" => Fintype.card (parts d₀ w (!r))
local notation "D" => (FrameCleanRef.shared d₀ w (!r))ᶜ
local notation "L" => restSplit d₀ w r
local notation "ρ" => hotJoint x k F s t

def directMap : Space a₀ →ₗ[ℝ] Space b where
  toFun z := (L z).1
  map_add' u y := by rw [restSplit_add,Prod.fst_add]
  map_smul' c z := by rw [restSplit_smul,Prod.smul_fst,RingHom.id_apply]

local notation "J" => directMap d₀ w r

theorem direct_project (z : Space a₀) :
    ‖J z‖^2 = ∑ i ∈ D, ⟪(F).basis i,z⟫^2 := by
  obtain ⟨u,hu⟩ := (coordinates x F).surjective (WithLp.toLp 2 (0,z))
  have hz : (F).part u = z := congrArg (fun z => (WithLp.ofLp z).2) hu
  change ‖(L z).1‖^2 = _
  rw [← hz,FrameCleanRef.other_sq d₀ w (!r) x v,Bool.not_not,EuclideanSpace.real_norm_sq_eq,
    ← Equiv.sum_comp (Fintype.equivFin (active d₀ w r))]
  exact sum_congr rfl fun i _ => congrArg (·^2) (restSplit_left x d₀ w r v u i)

def directMean (z : Tag x F) := J (tagMean x k F s z)

def directResidual (a : ℝ) (z : Direct x F) := a⁻¹ • J (Pilot.errorLetter x k F s z)

local notation "M₀" => directMean x d₀ w r v k s
local notation "R" => directResidual x d₀ w r v k s

include t in
theorem mean_meas : Measurable M₀ :=
  (J).continuous_of_finiteDimensional.measurable.comp (tagMean_meas x k F s t)

theorem direct_mean_lp : MemLp (M₀ ∘ Prod.fst) 2 ρ := by
  have hm : MemLp (tagMean x k F s ∘ Prod.fst) 2 ρ :=
    MemLp.of_bound ((tagMean_meas x k F s t).comp measurable_fst).aestronglyMeasurable
      ‖(F).symbol‖ (ae_of_all _ fun z => MeanDegrade.tagMean_bound x k F s z.1)
  exact hm.continuousLinearMap_comp (J).toContinuousLinearMap

include t in
theorem direct_meas (a : ℝ) : Measurable (R a) :=
  ((J).continuous_of_finiteDimensional.measurable.comp (Pilot.letter_meas x k F s t)).const_smul a⁻¹

theorem direct_lp (a : ℝ) : MemLp (R a) 2 ρ :=
  ((Pilot.letter_lp x k F s t).continuousLinearMap_comp (J).toContinuousLinearMap).const_smul a⁻¹

theorem direct_zero (a : ℝ) : (∫ z, R a z ∂ρ) = 0 := by
  let C := (J).toContinuousLinearMap
  have hi := (Pilot.letter_lp x k F s t).integrable (by norm_num)
  change (∫ z, a⁻¹ • C (Pilot.errorLetter x k F s z) ∂ρ) = 0
  erw [integral_smul,C.integral_comp_comm hi,Pilot.letter_centered,map_zero,smul_zero]

theorem direct_cost {a : ℝ} (ha : a^2 = v.g)
    (he : i.eB = ∫ y, partEnergy x k F s D y ∂PilotCharge.law x k F) :
    (∫ z, ‖R a z‖^2 ∂ρ) = i.eB/v.g := by
  have hh := Pilot.letter_cost x k F s t J D (direct_project x d₀ w r v)
  exact (residual_energy ρ ha (fun z => J (Pilot.errorLetter x k F s z))).trans
    (congrArg (· / v.g) (hh.trans he.symm))

theorem direct_eq (a : ℝ) (z : Direct x F) :
    R a z = a⁻¹ • ((L ((F).symbol z.2)).1 - M₀ z.1) := by
  unfold directResidual Pilot.errorLetter directMean
  erw [map_sub]
  rfl

end Six.OutputError.Reading
