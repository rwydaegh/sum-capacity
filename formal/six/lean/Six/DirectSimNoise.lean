import Six.DirectSimTarget
import Six.FineBlockNoise

/-! Scale the high coordinates and supply the missing variance from
fresh, independent diagonal Gaussians. -/

noncomputable section
namespace Six.DirectSim

open MeasureTheory ProbabilityTheory Letters.Channel GaussianInputs Concatenation
  HeatBlocks FineRotation Real

variable {l m : ℕ} (a : Fin m → ℝ) (Z : Fin l → ℝ) (W : Fin m → ℝ) {B : ℝ}

theorem scale_normal (ha : ∀ i, 0 ≤ a i) :
    MeasurePreserving (diag (basis m) a) (normal m B)
      (gaussian (basis m) (fun i => (a i)^2*B)) := by
  let e := basis m
  have hm : Measurable (fun z : Space m => √B • z) := measurable_id.const_smul (√B)
  refine ⟨(diag e a).continuous.measurable, ?_⟩
  rw [normal,Measure.map_map (diag e a).continuous.measurable hm,gaussian]
  congr 1
  funext z
  apply e.repr.injective
  ext i
  simp only [e,Function.comp_apply,OrthonormalBasis.repr_apply_apply,rootMap,
    diag_inner,real_inner_smul_right,sqrt_mul (sq_nonneg _),sqrt_sq (ha i),mul_assoc]

def increment (B : ℝ) : Measure (Space l × Space m) :=
  (gaussian (basis l) (fun i => Z i-B)).prod
    (gaussian (basis m) (fun i => W i-(a i)^2*B))

instance increment_probability (B : ℝ) : IsProbabilityMeasure (increment a Z W B) := by
  unfold increment
  infer_instance

def amplify (z : Space l × Space m) := (z.1,diag (basis m) a z.2)

theorem amplify_meas : Measurable (amplify (l := l) a) :=
  measurable_fst.prodMk ((diag (basis m) a).continuous.measurable.comp measurable_snd)

theorem amplify_add (z y : Space l × Space m) :
    amplify a (z+y) = amplify a z + amplify a y := by
  simp only [amplify, Prod.fst_add, Prod.snd_add, map_add, Prod.mk_add_mk]

theorem shifted_noise (hB : 0 ≤ B) (ha : ∀ i, 0 ≤ a i)
    (hz : ∀ i, B ≤ Z i) (hw : ∀ i, (a i)^2*B ≤ W i) :
    MeasurePreserving (fun z => amplify a z.1 + z.2)
      (((normal l B).prod (normal m B)).prod (increment a Z W B))
      ((gaussian (basis l) Z).prod (gaussian (basis m) W)) := by
  let S := fun i => (a i)^2*B
  have hp := FineBlock.gaussian_add (basis l) (fun _ => B) (fun i => Z i-B)
    (fun _ => hB) (fun i => sub_nonneg.mpr (hz i))
  have hq := FineBlock.gaussian_add (basis m) S (fun i => W i-S i)
    (fun i => mul_nonneg (sq_nonneg _) hB) (fun i => sub_nonneg.mpr (hw i))
  simp only [add_sub_cancel, FineBlock.gaussian_const] at hp
  simp only [add_sub_cancel] at hq
  have hr := ((MeasurePreserving.id (normal l B)).prod (scale_normal (B := B) a ha)).prod
    (MeasurePreserving.id (increment a Z W B))
  exact ((hp.prod hq).comp (regroup_law _ _ _ _)).comp hr

end Six.DirectSim
