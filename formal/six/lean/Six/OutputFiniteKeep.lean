import Six.HighExtras
import Six.Innovation

/-! The two readings in the retained experiment disclose finite
information about the original Gaussian. The auxiliary observation
is independent of the original noise and requires no moment bound. -/

noncomputable section
namespace Six.OutputFinite

open Letters.Channel GaussianInputs MeasureTheory ProbabilityTheory InformationTheory Real
  HighExtras Innovation FineRotation
open scoped ENNReal

section Processing

variable {Ω A U E Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace U]
    [MeasurableSpace E] [MeasurableSpace Ξ] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {γ : Measure E} [IsProbabilityMeasure γ] {ν : Measure Ξ}
    {S : Ω → A} {Z : Ω → E} {F : A → U} {T : Ξ → Ω}

theorem process (hs : Measurable S) (hz : Measurable Z) (hf : Measurable F)
    (ht : MeasurePreserving T ν μ) (hk : loss μ γ S Z ≠ ∞) :
    loss ν γ (F ∘ S ∘ T) (Z ∘ T) ≠ ∞ := by
  let : IsProbabilityMeasure (μ.map S) :=
    (Measure.isProbabilityMeasure_map_iff hs.aemeasurable).mpr inferInstance
  let : IsProbabilityMeasure (μ.map (fun x => (S x,Z x))) :=
    (Measure.isProbabilityMeasure_map_iff (hs.prodMk hz).aemeasurable).mpr inferInstance
  have he := ne_top_of_le_ne_top hk (klDiv_map_le _ _ (hf.prodMap (measurable_id (α := E))))
  have hp := Measure.map_prod_map (μ.map S) γ hf measurable_id
  rw [Measure.map_id] at hp
  rw [Measure.map_map (hf.prodMap measurable_id) (hs.prodMk hz),← hp,
    Measure.map_map hf hs,← ht.map_eq,Measure.map_map (by fun_prop) ht.measurable,
    Measure.map_map (hf.comp hs) ht.measurable] at he
  exact he

end Processing

variable {n : ℕ} {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {t d : ℝ}

local notation "E" => Space n
local notation "γ" => stdGaussian E
local notation "M" => Measure.prod (Innovation.law E) μ

private theorem reorder (t d : ℝ) :
    MeasurePreserving
      (fun z : Raw E × Ω => (((z.2,z.1.1),√t • z.1.2.1),√d • z.1.2.2))
      M (((μ.prod γ).prod (normal n t)).prod (normal n d)) := by
  have hp (p : ℝ) : MeasurePreserving (fun z : E => √p • z) γ (normal n p) :=
    ⟨measurable_id.const_smul (√p),rfl⟩
  have hf := ((measurePreserving_prodAssoc μ γ ((γ).prod γ)).symm
    MeasurableEquiv.prodAssoc).comp Measure.measurePreserving_swap
  have hg := ((measurePreserving_prodAssoc (μ.prod γ) γ γ).symm
    MeasurableEquiv.prodAssoc).comp hf
  exact (((MeasurePreserving.id (μ.prod γ)).prod (hp t)).prod (hp d)).comp hg

private theorem start (a : ℝ) :
    loss (μ.prod γ) (normal n (a^2)) Prod.fst (fun z => a • z.2) = 0 := by
  have hs := scale (n := n) a zero_le_one
  have hn : normal n 1 = γ := by simp [normal,show (fun z : E => z) = id from rfl]
  rw [hn,mul_one] at hs
  have hp : MeasurePreserving (fun z : Ω × E => (z.1,a • z.2))
      (μ.prod γ) (μ.prod (normal n (a^2))) := (MeasurePreserving.id μ).prod hs
  rw [loss,hp.map_eq,← Measure.fst,Measure.fst_prod,klDiv_self]

private theorem read_twice (a : ℝ) (D : E →L[ℝ] E) (b : ℝ)
    (ht : 0 < t) (hd : 0 < d) :
    loss (((μ.prod γ).prod (normal n t)).prod (normal n d)) (normal n (a^2))
      (fun z => ((z.1.1.1,b • (-D z.1.1.2) + z.1.2),-D z.1.1.2 + z.2))
      (fun z => a • z.1.1.2) ≠ ∞ := by
  have hi : MemLp id 2 γ := IsGaussian.memLp_two_id
  have hj : MemLp (fun z : Ω × E => -D z.2) 2 (μ.prod γ) :=
    ((hi.continuousLinearMap_comp D).neg).comp_snd μ
  have hu := disclose (μ.prod γ) (normal n (a^2)) measurable_fst
    (show Measurable (fun z : Ω × E => a • z.2) by fun_prop)
    (show Measurable (fun z : Ω × E => b • (-D z.2)) by fun_prop)
    ht (hj.const_smul b).norm.integrable_sq
  rw [start μ a] at hu
  have hk := ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr
    ⟨ENNReal.zero_ne_top,ENNReal.ofReal_ne_top⟩) hu
  have hv := disclose ((μ.prod γ).prod (normal n t)) (normal n (a^2))
    (show Measurable (fun z : (Ω × E) × E => (z.1.1,b • (-D z.1.2) + z.2)) by fun_prop)
    (show Measurable (fun z : (Ω × E) × E => a • z.1.2) by fun_prop)
    (show Measurable (fun z : (Ω × E) × E => -D z.1.2) by fun_prop) hd
    (hj.norm.integrable_sq.comp_fst (normal n t))
  exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hk,ENNReal.ofReal_ne_top⟩) hv

variable {κ : Type} [Fintype κ] (e : OrthonormalBasis κ ℝ (Space n)) (c s : κ → ℝ)
    {H : Ω → Space n} {θ : ℝ}

/-- The disclosed parts of the two measurements have independent
fresh Gaussian errors. Their common offset is measurable in the
auxiliary sample, so it can be restored after the disclosures. -/
theorem keep_finite (a : ℝ) (ht : 0 < θ) (ht' : θ < 1) (hd : 0 < d)
    (hm : Measurable H) :
    loss M (normal n (a^2)) (fun z => (keep e c s θ d z.1 (H z.2),z.2))
      (fun z => a • z.1.1) ≠ ∞ := by
  let F : (Ω × E) × E → Raw E × Ω := fun z =>
    ((H z.1.1,θ • FineRotation.diag e c (H z.1.1) + z.1.2,FineRotation.diag e c (H z.1.1) + z.2),z.1.1)
  have hf : Measurable F := by unfold F; fun_prop
  have hk := read_twice μ a (FineRotation.diag e s) θ (mul_pos ht (sub_pos.mpr ht')) hd
  have hp := process (by fun_prop) (by fun_prop) hf (reorder μ _ _) hk
  simpa only [Function.comp_def,F,keep,sub_eq_add_neg,smul_add,add_assoc] using hp

end Six.OutputFinite
