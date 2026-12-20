import Six.OutputAxesPaired
import Six.OutputAxesCanonical
import Six.OutputErrorDifference

/-! The two private offsets in the amplitude comparison. The first
uses the actual letter and private noise. The second uses the noisy
label mean, in the same units as the original letter. -/

noncomputable section
namespace Six.OutputSecond.Canonical
open Letters Letters.Channel FrameLabel Frames Comparison PilotCharge
  MeasureTheory ProbabilityTheory OutputError.Pilot FineRotation Real
open scoped ENNReal

variable {n : ℕ} (y : Word n) {P Q : Space n →ₗ[ℝ] Space n}
    (d : Planes.Decomposition P Q) (w : ℝ) (j : Bool) (v : Reference) (k : Constants)
    (s : Labels y k (design d w j y v))
    {i u : Row} (h : PilotCharge.Record y k (design d w j y v) s v i u)
    (S : Finset (Fin (design d w j y v).dimK)) (ξ : ℝ)

local notation "F" => design d w j y v
local notation "B" => pairedPart d w j
local notation "b" => MeanDegrade.count d w j
local notation "J" => errorLetter y k F s
local notation "η" => hotJoint y k F s h
local notation "A" => Space (PilotCharge.Design.dimV F)
local notation "γ" => stdGaussian A
local notation "L" => diag (restBasis d w j) (OutputError.sine d w j)
local notation "Ω" => Base y F S
local notation "ν" => Measure.prod (cleanLaw y k F s h S) γ
local notation "τ" => (1+ξ/4)

def weighted : A →L[ℝ] Space b := (L).comp (B).toContinuousLinearMap

local notation "W" => weighted y d w j v

def offset (z : Ω) := W (cleanSide y k F S z.1).2

def estimate (z : Ω) := W (√τ • meanRead y k F s S ξ z)

local notation "O" => offset y d w j v k S
local notation "N" => estimate y d w j v k s S ξ

theorem offset_meas : Measurable O :=
  (W).measurable.comp ((clean_side_meas y k F S).snd.comp measurable_fst)

include h in
theorem estimate_meas : Measurable N :=
  (W).measurable.comp ((mean_meas y k F s h S ξ).const_smul (√τ))

private theorem contract (z : A) : ‖W z‖^2 ≤ ‖B z‖^2 := by
  change ‖L (B z)‖^2 ≤ _
  simp only [← (restBasis d w j).sum_sq_inner_right,diag_inner,mul_pow]
  apply Finset.sum_le_sum
  intro l _
  apply mul_le_of_le_one_left (sq_nonneg _)
  have he : (OutputError.sine d w j l)^2 + (OutputError.cosine d w j l)^2 = 1 :=
    (s_c _).2.2
  linarith only [he,sq_nonneg (OutputError.cosine d w j l)]

private theorem weighted_cost :
    (∫ z, ‖W (J z)‖^2 ∂η) ≤
      ∫ z, partEnergy y k F s (FrameCleanRef.shared d w j)ᶜ z ∂PilotCharge.law y k F := by
  have he := letter_lp y k F s h
  have hp := he.continuousLinearMap_comp (B).toContinuousLinearMap
  have ha := he.continuousLinearMap_comp W
  exact (integral_mono ha.norm.integrable_sq hp.norm.integrable_sq
    (fun z => contract y d w j v (J z))).trans (paired_cost y d w j v k s h)

private theorem noise_bound {Ξ : Type} [MeasurableSpace Ξ] {μ : Measure Ξ} {Z : Ξ → A}
    (hz : MeasurePreserving Z μ γ) :
    (∫ z, ‖W (Z z)‖^2 ∂μ) ≤ Frames.B d w :=
  (hz.hasLaw.integral_comp ((W).measurable.norm.pow_const 2).aestronglyMeasurable).trans_le
    (paired_noise d w j)

theorem correction_energy {f : Frame} {row : Row}
    (hξ : 0 < ξ) (hξ' : ξ < 1) (hB : f.B = Frames.B d w)
    (he : row.eB = ∫ z, partEnergy y k F s (FrameCleanRef.shared d w j)ᶜ z ∂PilotCharge.law y k F) :
    MemLp O 2 ν ∧ MemLp N 2 ν ∧
    (∫ z, ‖N z - O z‖^2 ∂ν) ≤ (3*(√f.B+√row.eB))^2 := by
  let T := fun z : Ω => (cleanTag y F S z.1,z.1.1.1.2.2)
  have hp : MeasurePreserving (fun z : SyncJoin.Source y F =>
      (MeanDegrade.tag y F z,z.2.2)) (SyncJoin.source y k F s h) η :=
    ⟨(MeanDegrade.tag_meas y F).prodMk measurable_snd.snd,MeanDegrade.joint y k F s h⟩
  have ht : MeasurePreserving T ν η :=
    hp.comp (measurePreserving_fst.comp (measurePreserving_fst.comp measurePreserving_fst))
  have hz : MeasurePreserving (fun z : Ω => z.1.2) ν γ :=
    measurePreserving_snd.comp measurePreserving_fst
  have hg : MeasurePreserving Prod.snd ν γ := measurePreserving_snd
  let X := fun z => W ((F).symbol (T z).2)
  let Y := fun z => W (tagMean y k F s (T z).1)
  let Z := fun z : Ω => W z.1.2
  let G := fun z : Ω => W z.2
  have hx : MemLp X 2 ν := by
    have hu : MemLp (fun z => (F).symbol (T z).2) 2 ν :=
      MemLp.of_bound ((measurable_of_finite (F).symbol).comp ht.measurable.snd).aestronglyMeasurable
        ‖(F).symbol‖ (ae_of_all _ fun z => norm_le_pi_norm (F).symbol (T z).2)
    exact hu.continuousLinearMap_comp W
  have hy : MemLp Y 2 ν := by
    have hu : MemLp (fun z => tagMean y k F s (T z).1) 2 ν :=
      MemLp.of_bound ((tagMean_meas y k F s h).comp ht.measurable.fst).aestronglyMeasurable
        ‖(F).symbol‖ (ae_of_all _ fun z => MeanDegrade.tagMean_bound y k F s (T z).1)
    exact hu.continuousLinearMap_comp W
  have hw := (show MemLp id 2 γ from IsGaussian.memLp_two_id).continuousLinearMap_comp W
  have hd : MemLp Z 2 ν := hw.comp_measurePreserving hz
  have hf : MemLp G 2 ν := hw.comp_measurePreserving hg
  have ho (z) : O z = X z + Z z := map_add W _ _
  have hn (z) : N z = Y z + √τ • G z := by
    rw [estimate,meanRead,smul_add,smul_inv_smul₀ (sqrt_pos.mpr (by positivity : 0 < τ)).ne',
      map_add,map_smul]
  have h₁ : (∫ z, ‖X z-Y z‖^2 ∂ν) ≤ row.eB := by
    rw [he]
    have hm := (W).measurable.comp (OutputError.Pilot.letter_meas y k F s h)
    have h₀ := ht.hasLaw.integral_comp (hm.norm.pow_const 2).aestronglyMeasurable
    have hc (z) : X z - Y z = W (J (T z)) := (map_sub W _ _).symm
    simp_rw [hc]
    exact h₀.trans_le (weighted_cost y d w j v k s h)
  refine ⟨?_,?_,OutputError.Reading.correction_energy hx hy hd hf ho hn
    (by positivity : 0 ≤ τ) (by linarith only [hξ']) h₁
    ((noise_bound y d w j v hz).trans_eq hB.symm) ((noise_bound y d w j v hg).trans_eq hB.symm)⟩
  · rw [funext ho]
    exact hx.add hd
  · rw [funext hn]
    exact hy.add (hf.const_smul (√τ))

end Six.OutputSecond.Canonical
