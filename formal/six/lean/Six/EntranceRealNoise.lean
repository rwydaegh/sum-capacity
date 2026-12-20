import Six.RealStopAxes
import Six.MeanDegradeLow

/-! Split the standard Gaussian of the receiver into the pilot noises
revealed to the conditional experiment and the fresh residual noise.
The first pilot noise absorbs the sign of the physical gain. -/

noncomputable section
namespace Six.EntranceReal.Measured

open MeasureTheory ProbabilityTheory Letters.Channel GaussianInputs Real Comparison
  FrameLabel Frames MeanDegrade DirectSim Finset SyncJoin
open scoped Classical RealInnerProductSpace

variable {n : ℕ} {P Q : Space n →ₗ[ℝ] Space n} (d : Planes.Decomposition P Q)
    (w : ℝ) (j : Bool) (x : Word n) (v : Reference)

local notation "I" => Frames.active d w (!j)
local notation "q" => Fintype.card (↥(I) ⊕ Fin 0)
local notation "r" => Fintype.card (parts d w (!j))
local notation "c" => Fintype.card (DirectSim.weak d w j)
local notation "l" => Fintype.card (bothLow d w)
local notation "a" => MeanDegrade.count d w (!j)
local notation "E" => FrameLabel.direct d w (!j)
local notation "F" => FrameLabel.design d w (!j) x v
local notation "σ" => Stop.axes d w (!j) x v

def slotEquiv : Fin c ≃ Fin q :=
  Equiv.ofBijective (slot d w j) ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨(slot d w j).injective,by simp only [Fintype.card_fin,Fintype.card_sum,Nat.add_zero,
      weak_card]⟩)

def fillNoise : Space a ≃ₗᵢ[ℝ] Space q :=
  (weakMap d w j).symm.trans (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (slotEquiv d w j))

theorem fillNoise_eq (z : Space a) : weakMap d w j (unpack d w j (fillNoise d w j z)) = z := by
  apply (weakMap d w j).symm.injective
  rw [LinearIsometryEquiv.symm_apply_apply]
  ext i
  change (weakMap d w j).symm z ((slotEquiv d w j).symm (slotEquiv d w j i)) = _
  rw [Equiv.symm_apply_apply]

theorem axes_normal :
    MeasurePreserving σ (stdGaussian (Space n))
      (((stdGaussian (Space a)).prod (stdGaussian (Space l))).prod (stdGaussian (Space r))) := by
  have hp := LowAxes.standard E (parts d w (!j))
  exact ((split_std (MeanDegrade.slots d w (!j))).prod
    (MeasurePreserving.id (stdGaussian (Space r)))).comp hp

def extraNoise (b : ℝ) (z : Space n) :=
  stack (b • fillNoise d w j (σ z).1.1) (σ z).1.2

def separate (b : ℝ) (z : Space n) := (extraNoise d w j x v b z,(F).part z)

set_option maxHeartbeats 600000 in
theorem separate_law (b : ℝ) (hb : b^2 = 1) :
    MeasurePreserving (separate d w j x v b) (stdGaussian (Space n))
      ((normal (q+l) 1).prod (stdGaussian (Space r))) := by
  have hn (s : ℕ) : normal s 1 = stdGaussian (Space s) := by simp [normal]
  have hi : MeasurePreserving (fillNoise d w j) (stdGaussian (Space a)) (stdGaussian (Space q)) :=
    ⟨(fillNoise d w j).continuous.measurable,stdGaussian_map _⟩
  have hc := GaussianInputs.scale (n := q) b (show (0:ℝ) ≤ 1 by norm_num)
  rw [hb,mul_one,hn] at hc
  have hp : MeasurePreserving (pack q l) ((stdGaussian (Space q)).prod (stdGaussian (Space l)))
      (normal (q+l) 1) := by
    rw [hn]
    exact ⟨(pack q l).measurable,pack_std _ _⟩
  have hs := hp.comp ((hc.comp hi).prod (MeasurePreserving.id (stdGaussian (Space l))))
  exact (hs.prod (MeasurePreserving.id (stdGaussian (Space r)))).comp (axes_normal d w j x v)

end Six.EntranceReal.Measured
