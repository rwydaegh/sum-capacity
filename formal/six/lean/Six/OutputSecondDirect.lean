import Six.OutputSecondMoment

/-! The direct observation can be continued to the independent pilot
with all side observations retained. The bound is in doubled nats.
It holds for either sign of the physical gain. -/

noncomputable section
namespace Six.OutputSecond

open Letters.Channel GaussianInputs MeasureTheory ProbabilityTheory InformationTheory
  Real HeatShift Comparison PhasePrice
open scoped ENNReal

variable {Ω U : Type} [MeasurableSpace Ω] [MeasurableSpace U] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} {X R Z G : Ω → Space n} {V : Ω → U}
    {a g θ p : ℝ}

private theorem add_normal (n : ℕ) {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    MeasurePreserving (fun z : Space n × Space n => z.1 + z.2)
      ((normal n u).prod (normal n t)) (normal n (u+t)) := by
  have he : GaussianInputs.mix (n := n) 1 = fun z => z.1 + z.2 := by
    funext z
    simp [GaussianInputs.mix]
  simpa only [he, one_pow, one_mul] using (mix_law (n := n) 1 hu ht)

theorem direct_law (hx : Measurable X) (hv : Measurable V) (ha : a^2 = g)
    (ht : g < θ) (hu : MeasurePreserving G μ (stdGaussian (Space n)))
    (hi : IndepFun (fun ω => (X ω,V ω)) G μ) :
    observation μ (fun ω => X ω + a • G ω) V (normal n (θ-g)) =
      observation μ X V (normal n θ) := by
  let L : Ω → Space n × U := fun w => (X w,V w)
  have hl : Measurable L := hx.prodMk hv
  let ν := μ.map L
  let : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hl.aemeasurable).mpr
    inferInstance
  have hp : MeasurePreserving (fun w => (L w,G w)) μ (ν.prod (normal n 1)) := by
    refine ⟨hl.prodMk hu.measurable, ?_⟩
    rw [hi.map_prod_eq_prod_map_map hl.aemeasurable hu.measurable.aemeasurable, hu.map_eq]
    have hn : normal n 1 = stdGaussian (Space n) := by simp [normal,show (fun z : Space n => z) = id from rfl]
    rw [hn]
  have hs := scale (n := n) a zero_le_one
  rw [ha,mul_one] at hs
  have hz := (add_normal n (ha ▸ sq_nonneg a) (sub_nonneg.mpr ht.le)).comp
    (hs.prod (MeasurePreserving.id (normal n (θ-g))))
  have he := ((MeasurePreserving.id ν).prod hz).comp
    ((measurePreserving_prodAssoc ν (normal n 1) (normal n (θ-g))).comp
      (hp.prod (MeasurePreserving.id (normal n (θ-g)))))
  rw [add_sub_cancel] at he
  let f := fun z : (Space n × U) × Space n => (z.1.1 + z.2,z.1.2)
  have hf : Measurable f := by unfold f; fun_prop
  have h₀ : MeasurePreserving L μ ν := ⟨hl,rfl⟩
  have h₁ := h₀.prod (MeasurePreserving.id (normal n θ))
  have h := (congrArg (Measure.map f) he.map_eq).trans
    (congrArg (Measure.map f) h₁.map_eq).symm
  rw [Measure.map_map hf he.measurable, Measure.map_map hf h₁.measurable] at h
  refine Eq.trans ?_ h
  refine congrArg (Measure.map · _) (funext fun z => ?_)
  exact Prod.ext (add_assoc _ _ _) rfl

def conditionalKL (μ : Measure Ω) (X : Ω → Space n) (V : Ω → U) (B : ℝ) :=
  klDiv (μ.map (fun ω => (X ω,V ω))) ((normal n B).prod (μ.map V))

def afterKL (μ : Measure Ω) (X : Ω → Space n) (V : Ω → U) (p θ : ℝ) :=
  klDiv (observation μ X V (normal n θ)) ((normal n (p+θ)).prod (μ.map V))

def conditionalH (μ : Measure Ω) (X : Ω → Space n) (V : Ω → U) (B : ℝ) :=
  n * log B + (∫ ω, ‖X ω‖^2 ∂μ)/B - n - 2 * (conditionalKL μ X V B).toReal

theorem direct_shift (hx : Measurable X) (hr : Measurable R)
    (hv : Measurable V) (ha : a^2 = g) (ht : g < θ) (hp : 0 < p+g)
    (hz : Measurable Z) (hu : MeasurePreserving G μ (stdGaussian (Space n)))
    (hi : IndepFun (fun ω => (X ω,V ω)) G μ)
    (hd : Integrable (fun ω => ‖X ω + a • G ω - receivedA X R Z a ω‖^2) μ) :
    afterKL μ X V p θ ≤ conditionalKL μ (receivedA X R Z a) V (p+g) +
      ENNReal.ofReal ((∫ ω, ‖X ω + a • G ω - receivedA X R Z a ω‖^2 ∂μ)/(2*(θ-g))) := by
  have hm : Measurable (receivedA X R Z a) := hx.add ((hr.add hz).const_smul a)
  have hm' : Measurable (fun ω => X ω + a • G ω) := hx.add (hu.measurable.const_smul a)
  have h := conditional_shift μ (normal n (p+g)) hm hm' hv (sub_pos.mpr ht) hd
  dsimp only at h
  rw [direct_law hx hv ha ht hu hi, (add_normal n hp.le (sub_nonneg.mpr ht.le)).map_eq,
    add_assoc p, add_sub_cancel] at h
  exact h

/-- The conditional A entropy at the actual gain. The squared
transport cost and the Gaussian reference moment use the same risk. -/
theorem direct_entropy (hx : Measurable X) (hr : Measurable R) (hv : Measurable V)
    (ha : a^2 = g) (ht : g < θ) (hp : 0 < p+g)
    (hx' : MemLp X 2 μ) (hr' : MemLp R 2 μ)
    (hz : MeasurePreserving Z μ (stdGaussian (Space n)))
    (hu : MeasurePreserving G μ (stdGaussian (Space n)))
    (h₀ : (∫ ω, X ω ∂μ) = 0)
    (hi : IndepFun X (fun ω => R ω + Z ω) μ)
    (hj : IndepFun R G μ)
    (hk : IndepFun (fun ω => (X ω,V ω)) G μ)
    (hf : conditionalKL μ (receivedA X R Z a) V (p+g) ≠ ∞) :
    afterKL μ X V p θ ≠ ∞ ∧
    conditionalH μ (receivedA X R Z a) V (p+g) ≤
      n*log (p+g) + ((∫ ω, ‖X ω‖^2 ∂μ) - n*p)/(p+g) -
      2 * (afterKL μ X V p θ).toReal +
      (2*g*risk μ R Z G/(p+g) + 2*g*risk μ R Z G/(θ-g)) := by
  obtain ⟨hm,hd,hcost⟩ := direct_moments ha hx' hr' hz hu h₀ hi hj
  have he := direct_shift hx hr hv ha ht hp hz.measurable hu hk hd
  have h := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf,ENNReal.ofReal_ne_top⟩) he
  rw [ENNReal.toReal_add hf ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (div_nonneg (integral_nonneg (fun _ => sq_nonneg _))
      (mul_nonneg zero_le_two (sub_nonneg.mpr ht.le)))] at h
  refine ⟨ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hf,ENNReal.ofReal_ne_top⟩) he,?_⟩
  have hs := div_le_div_of_nonneg_right hcost (mul_nonneg zero_le_two (sub_nonneg.mpr ht.le))
  have hm' := div_le_div_of_nonneg_right hm hp.le
  have hbase : ((∫ ω, ‖X ω‖^2 ∂μ) + n*g + 2*g*risk μ R Z G)/(p+g) =
      ((∫ ω, ‖X ω‖^2 ∂μ) - n*p)/(p+g) + n + 2*g*risk μ R Z G/(p+g) := by
    field_simp
    ring
  rw [hbase] at hm'
  rw [conditionalH]
  have hrisk : 2*g*risk μ R Z G/(θ-g) = 2*(2*g*risk μ R Z G/(2*(θ-g))) := by
    rw [← mul_div_assoc,mul_div_mul_left _ _ two_ne_zero]
  rw [hrisk]
  linarith only [hm',h,hs]

end Six.OutputSecond
