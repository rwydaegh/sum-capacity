import Six.OutputAxesPaired
import Six.OutputSecondCorrection
import Six.OutputAxesCanonical

/-! The rotation price follows from two independent noises. One is
the posterior innovation of the high pilot. The other is the part
noise, restricted to the paired planes. -/

noncomputable section
namespace Six.OutputSecond
open Letters Letters.Channel FrameLabel Frames Comparison PilotCharge
  MeasureTheory ProbabilityTheory OutputError.Pilot FineRotation Real
open scoped ENNReal

section Joint
open Canonical

variable {n : ℕ} (y : Word n) (k : Constants) (G : Design y) (s : Labels y k G)
    {v : Reference} {i j : Row} (h : PilotCharge.Record y k G s v i j)
    (S : Finset (Fin G.dimK)) (b : ℕ)

theorem Canonical.private_joint :
    MeasurePreserving (fun z => ((label y G S b z,letter y G S b z),privateNoise y G S b z))
      (sample y k G s h S b) ((hotJoint y k G s h).prod (stdGaussian (Space G.dimV))) := by
  have hp : MeasurePreserving (fun z : SyncJoin.Source y G =>
      (MeanDegrade.tag y G z,z.2.2)) (SyncJoin.source y k G s h) (hotJoint y k G s h) :=
    ⟨(MeanDegrade.tag_meas y G).prodMk measurable_snd.snd,MeanDegrade.joint y k G s h⟩
  have ht : MeasurePreserving (fun z : State y G S b => z.1.1.1)
      (sample y k G s h S b) (cleanLaw y k G s h S) :=
    measurePreserving_fst.comp (measurePreserving_fst.comp measurePreserving_fst)
  exact ((hp.comp measurePreserving_fst).prod
    (MeasurePreserving.id (stdGaussian (Space G.dimV)))).comp ht

end Joint

variable {n : ℕ} (y : Word n) {P Q : Space n →ₗ[ℝ] Space n}
    (d : Planes.Decomposition P Q) (w : ℝ) (j : Bool) (v : Reference) (k : Constants)
    (s : Labels y k (design d w j y v))
    {i u : Row} (h : PilotCharge.Record y k (design d w j y v) s v u i)
    {Ω U : Type} [MeasurableSpace Ω] [MeasurableSpace U] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {C : Ω → U} {L : Ω → Tag y (design d w j y v)}
    {I : Ω → Fin (design d w j y v).count} {Z : Ω → Space (design d w j y v).dimV}
    {X X' W : Ω → Space (MeanDegrade.count d w j)}
    {M : U × Tag y (design d w j y v) → Space (MeanDegrade.count d w j)}
    {f : Frame}

local notation "F" => design d w j y v
local notation "B" => pairedPart d w j
local notation "b" => MeanDegrade.count d w j
local notation "J" => errorLetter y k F s
local notation "η" => hotJoint y k F s h
local notation "γ" => stdGaussian (Space (PilotCharge.Design.dimV F))
local notation "e" => restBasis d w j
local notation "c₀" => diag e (OutputError.cosine d w j)
local notation "s₀" => diag e (OutputError.sine d w j)
local notation "T" => (fun z => (L z,I z))
local notation "S" => (fun z => (C z,L z))
local notation "V" => tagMean y k F s
local notation "τ" => OutputError.v₀ k.θ (OutputError.d v.g)

private theorem paired_restore (a z t : Space (Fintype.card (parts d w j))) :
    B (a+z) = B (a-t) + B z + B t := by
  rw [map_add,map_sub]
  abel

theorem paired_correction
    (hg : 0 < v.g) (ht : k.θ < 1) (hB : f.B = Frames.B d w)
    (hu : (∫ z, partEnergy y k F s (FrameCleanRef.shared d w j)ᶜ z ∂PilotCharge.law y k F) ≤ u.eB)
    (hs : Measurable S) (hx : Measurable X)
    (hx' : MemLp X 2 μ) (hk : conditionalKL μ X S 1 ≠ ∞)
    (hm : Measurable M) (hm' : MemLp (M ∘ S) 2 μ)
    (hw : MeasurePreserving W μ (stdGaussian (Space b)))
    (hi : IndepFun W (fun z => ((S z,I z),Z z)) μ)
    (hj : MeasurePreserving (fun z => (T z,Z z)) μ ((η).prod γ))
    (h₁ : ∀ z, X' z = √τ • W z + M (S z))
    (h₂ : ∀ z, X z = c₀ (X' z) + s₀ (B ((F).symbol (I z) + Z z))) :
    conditionalH μ X S 1 - conditionalH μ X' S 1 ≤ OutputError.rotation k v f u := by
  let R := B ∘ J
  let a := fun z : U × Tag y F => B (V z.2)
  have hp : MeasurePreserving T μ η := measurePreserving_fst.comp hj
  have hz : MeasurePreserving Z μ γ := measurePreserving_snd.comp hj
  have hb := (B).continuous_of_finiteDimensional.measurable
  have hr : Measurable R := hb.comp (OutputError.Pilot.letter_meas y k F s h)
  have hd : Measurable a := hb.comp ((tagMean_meas y k F s h).comp measurable_snd)
  have hd' : MemLp (a ∘ S) 2 μ := by
    have hh : MemLp (V ∘ L) 2 μ :=
      MemLp.of_bound ((tagMean_meas y k F s h).comp hs.snd).aestronglyMeasurable
        ‖(F).symbol‖ (ae_of_all _ fun z => MeanDegrade.tagMean_bound y k F s (L z))
    exact hh.continuousLinearMap_comp (B).toContinuousLinearMap
  have hR : MemLp (R ∘ T) 2 μ :=
    ((letter_lp y k F s h).continuousLinearMap_comp (B).toContinuousLinearMap).comp_measurePreserving hp
  have hZ : MemLp ((B) ∘ Z) 2 μ :=
    ((show MemLp id 2 γ from IsGaussian.memLp_two_id).continuousLinearMap_comp
      (B).toContinuousLinearMap).comp_measurePreserving hz
  have h₀ : (∫ z, s₀ (B (Z z)) ∂μ) = 0 :=
    (hz.hasLaw.integral_comp ((s₀).measurable.comp hb).aestronglyMeasurable).trans (paired_zero d w j)
  have hnoise : (∫ z, ‖s₀ (B (Z z))‖^2 ∂μ) ≤ Frames.B d w :=
    (hz.hasLaw.integral_comp (((s₀).measurable.comp hb).norm.pow_const 2).aestronglyMeasurable).trans_le
      (paired_noise d w j)
  have hε : (∫ z, ‖R (T z)‖^2 ∂μ) ≤ u.eB :=
    (hp.hasLaw.integral_comp (hr.norm.pow_const 2).aestronglyMeasurable).trans_le
      ((paired_cost y d w j v k s h).trans hu)
  have hi₀ : IndepFun W S μ := hi.comp measurable_id measurable_fst.fst
  have hi₁ : IndepFun W (fun z => R (T z) + B (Z z)) μ :=
    hi.comp measurable_id ((hr.comp (measurable_fst.fst.snd.prodMk measurable_fst.snd)).add
      (hb.comp measurable_snd))
  have hi₂ : IndepFun ((B) ∘ Z) (R ∘ T) μ :=
    ((indepFun_iff_hasLaw_prodMk_prod hp.hasLaw hz.hasLaw).mpr hj.hasLaw).symm.comp hb hr
  refine correction d w j e hg ht hB hs hx hx' hk hm hd hm' hd' hw hZ h₀ hnoise hR hε
    hi₀ hi₁ hi₂ h₁ (fun z => ?_)
  rw [h₂]
  exact congrArg (fun q => c₀ (X' z) + s₀ q) (paired_restore d w j ((F).symbol (I z))
    (Z z) (V (L z)))

end Six.OutputSecond
