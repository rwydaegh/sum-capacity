import Six.SyncJoinTerminal
import Six.HighActual

/-! The two signals sent to the synchronized flow are centered in
the original pilot and label experiment. -/

noncomputable section
namespace Six.MeanDegrade

open MeasureTheory ProbabilityTheory InformationTheory Letters Letters.Channel GaussianInputs
  Real Comparison PilotCharge SyncJoin
open scoped ENNReal

variable {n : ℕ} (x : Word n) (k : Constants) (d : Design x) (s : Labels x k d)
    {v : Reference} {i j : Row} (h : Record x k d s v i j)

local notation "μ" => source x k d s h
local notation "T" => Tag x d

def tag (z : Source x d) : T := (z.1,z.2.1)

theorem tag_meas : Measurable (tag x d) := measurable_fst.prodMk measurable_snd.fst

theorem joint :
    (μ).map (fun z => (tag x d z,z.2.2)) = hotJoint x k d s h := by
  rw [source,labelKernel,← Measure.compProd_assoc',
    Measure.map_map ((tag_meas x d).prodMk measurable_snd.snd) MeasurableEquiv.prodAssoc.measurable]
  exact Measure.map_id

theorem tags : MeasurePreserving (tag x d) μ (hotTags x k d s h) := by
  have he := congrArg Measure.fst (joint x k d s h)
  rw [Measure.fst_map_prodMk (tag_meas x d) measurable_snd.snd,hotJoint,
    Measure.fst_compProd] at he
  exact ⟨tag_meas x d,he⟩

theorem moments (hθ : 0 < k.θ) :
    (∫ z, pilot x k d z ∂μ) = 0 ∧ (∫ z, d.symbol z.2.2 ∂μ) = 0 := by
  have hp := hot_pilot x k d s h hθ
  have hs : Measurable (fun z : T × Fin d.count => (√k.θ • z.1.1, d.symbol z.2)) :=
    (measurable_fst.fst.const_smul (√k.θ)).prodMk ((measurable_of_finite _).comp measurable_snd)
  rw [← joint x k d s h, Measure.map_map hs ((tag_meas x d).prodMk measurable_snd.snd)] at hp
  have h₁ := congrArg Measure.fst hp
  have h₂ := congrArg Measure.snd hp
  have hA := (measurable_of_finite (fun i => d.pilot (x.X i)))
  have hV := (measurable_of_finite (fun i => d.part (x.X i)))
  have hC : Measurable (fun z : Source x d => d.symbol z.2.2) := (measurable_of_finite d.symbol).comp
    measurable_snd.snd
  have hm : Measurable (fun z : x.I × Space d.dimK => d.pilot (x.X z.1) + z.2) := ((hA.comp (measurable_fst (β := Space d.dimK))).add measurable_snd)
  have he : MeasurePreserving (fun z : Source x d => d.symbol z.2.2) μ
      ((x.p.dist.prod (normal d.dimK k.θ)).map (fun z => d.part (x.X z.1))) := by
    refine ⟨hC,?_⟩
    erw [Measure.snd_map_prodMk (pilot_meas x k d) hC,
      Measure.snd_map_prodMk hm (hV.comp measurable_fst)] at h₂
    exact h₂
  have hf : MeasurePreserving (pilot x k d) μ
      ((x.p.dist.prod (normal d.dimK k.θ)).map (fun z => d.pilot (x.X z.1) + z.2)) := by
    refine ⟨pilot_meas x k d,?_⟩
    erw [Measure.fst_map_prodMk (pilot_meas x k d) hC,
      Measure.fst_map_prodMk hm (hV.comp measurable_fst)] at h₁
    exact h₁
  constructor
  · have hn : MemLp id 2 (normal d.dimK k.θ) :=
      (memLp_two_iff_integrable_sq_norm measurable_id.aestronglyMeasurable).mpr (normal_energy _ _)
    have hi : Integrable (fun i => d.pilot (x.X i)) x.p.dist := Integrable.of_finite
    refine (hf.hasLaw.integral_comp (f := id) measurable_id.aestronglyMeasurable).trans ?_
    rw [integral_map hm.aemeasurable measurable_id.aestronglyMeasurable]
    simp only [id_eq]
    erw [integral_add (hi.comp_fst _) ((hn.integrable (by norm_num)).comp_snd _),
      integral_fun_fst (fun i => d.pilot (x.X i)), integral_fun_snd id]
    simp only [id_eq,probReal_univ, one_smul, Entropy.Law.integral_dist, ← map_smul, ← map_sum,
      x.centered,map_zero,zero_add]
    rw [normal, integral_map (by fun_prop) (by fun_prop), integral_smul,
      integral_id_stdGaussian, smul_zero]
  · refine (he.hasLaw.integral_comp (f := id) measurable_id.aestronglyMeasurable).trans ?_
    rw [integral_map (show Measurable (fun z : x.I × Space d.dimK => d.part (x.X z.1)) from hV.comp measurable_fst).aemeasurable measurable_id.aestronglyMeasurable]
    simp only [id_eq,integral_fun_fst (fun i => d.part (x.X i)),probReal_univ,one_smul,Entropy.Law.integral_dist,
      ← map_smul,← map_sum,x.centered,map_zero]

theorem pilot_center (hθ : 0 < k.θ) : (∫ z, pilot x k d z ∂μ) = 0 :=
  (moments x k d s h hθ).1

theorem signal_center (a : Fin d.dimV → ℝ) (hθ : 0 < k.θ) :
    (∫ z, signal x k d s a z ∂μ) = 0 := by
  let C (z : Source x d) := z.2.2
  have hc : Measurable C := measurable_snd.snd
  have he := conditional_symbol x k d s h μ (tag_meas x d) hc (joint x k d s h)
  have hu : (∫ z, tagMean x k d s (tag x d z) ∂μ) = 0 :=
    (integral_congr_ae he.symm).trans ((integral_condExp (tag_meas x d).comap_le).trans
      (moments x k d s h hθ).2)
  have hi : Integrable (tagMean x k d s ∘ tag x d) μ :=
    integrable_condExp.congr he
  unfold SyncJoin.signal SyncJoin.mean
  change (∫ z, HeatBlocks.inverseRoot d.basis a ((tagMean x k d s ∘ tag x d) z) ∂μ) = 0
  rw [ContinuousLinearMap.integral_comp_comm (HeatBlocks.inverseRoot d.basis a) hi]
  exact (congrArg (HeatBlocks.inverseRoot d.basis a) hu).trans (map_zero _)

end Six.MeanDegrade
