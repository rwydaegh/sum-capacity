import Six.AngleBridge
import Six.HotAugment
import Six.NoisyDisclosure

/-! The terminal reading of the normalized high word. Rescaling the
observation of W and using the remaining noise budget gives precisely
the high word at heat two, with Gaussian reference variance three. -/

noncomputable section
namespace Six.MeanDegrade

open MeasureTheory ProbabilityTheory InformationTheory Letters Letters.Channel
  GaussianInputs Real AngleGeometry Comparison
open scoped ENNReal

variable {n : ℕ} (μ : Measure (Space n)) [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
theorem heat_eq (a t : ℝ) :
    heat μ a t = (μ.prod (normal n t)).map (fun z => a • z.1 + z.2) := by
  have hm : Measurable (fun z : Space n => √t • z) := by fun_prop
  have hp := Measure.map_prod_map μ (stdGaussian (Space n)) measurable_id hm
  rw [Measure.map_id] at hp
  rw [normal, hp, Measure.map_map (by fun_prop) (measurable_id.prodMap hm)]
  rfl

theorem heat_normal (a : ℝ) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    heat (normal n s) a t = normal n (a^2*s+t) := by
  rw [heat_eq]
  exact ((HotAugment.normal_add n (mul_nonneg (sq_nonneg a) hs) ht).comp
    ((GaussianInputs.scale a hs).prod (MeasurePreserving.id (normal n t)))).map_eq

theorem heat_comp (a b : ℝ) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    heat (heat μ a s) b t = heat μ (b*a) (b^2*s+t) := by
  have hg := (HotAugment.normal_add n (mul_nonneg (sq_nonneg b) hs) ht).comp
    ((GaussianInputs.scale b hs).prod (MeasurePreserving.id (normal n t)))
  have hp := ((MeasurePreserving.id μ).prod hg).comp
    (measurePreserving_prodAssoc μ (normal n s) (normal n t))
  have hm (d : ℝ) : Measurable (fun z : Space n × Space n => d • z.1 + z.2) := by fun_prop
  rw [heat_eq,heat_eq,heat_eq,NoisyDisclosure.append_map (μ.prod (normal n s)) _ (hm a) (hm b),
    ← hp.map_eq, Measure.map_map (hm (b*a)) hp.measurable]
  congr 1
  funext z
  change b • (a • z.1.1 + z.1.2) + z.2 = (b*a) • z.1.1 + (b • z.1.2 + z.2)
  rw [smul_add, smul_smul, add_assoc]

theorem heat_contract (ρ : Measure (Space n)) [IsProbabilityMeasure ρ] (a t : ℝ) :
    klDiv (heat μ a t) (heat ρ a t) ≤ klDiv μ ρ := by
  have hm : Measurable (fun z : Space n × Space n => a • z.1 + z.2) := by fun_prop
  rw [heat_eq, heat_eq]
  refine (klDiv_map_le _ _ hm).trans_eq ?_
  simpa only [Measure.compProd_const] using klDiv_compProd_left μ ρ
    (Kernel.const (Space n) (normal n t))

variable (b : Heats)

def highWord := (heat μ (√(exp 1*b.ell)) b.d).map (fun y => (√b.q)⁻¹ • y)

instance highWord_probability : IsProbabilityMeasure (highWord μ b) :=
  (Measure.isProbabilityMeasure_map_iff
    (show Measurable (fun y : Space n => (√b.q)⁻¹ • y) by fun_prop).aemeasurable).mpr inferInstance

def highLoss :=
  2 * (klDiv (heat (highWord μ b) 1 1.6) (normal n 2.6)).toReal

theorem d_pos : 0 < b.d := mul_pos (exp_pos _) b.η_pos

theorem high_read :
    heat (highWord μ b) 1 1.6 =
      heat μ ((√b.q)⁻¹ * √(exp 1*b.ell)) (b.d/b.q+1.6) := by
  have he : heat (highWord μ b) 1 1.6 =
      heat (heat μ (√(exp 1*b.ell)) b.d) (√b.q)⁻¹ 1.6 := by
    rw [heat_eq, highWord, NoisyDisclosure.append_map _ _
      (show Measurable (fun y : Space n => (√b.q)⁻¹ • y) by fun_prop)
      (show Measurable (fun z : Space n × Space n => (1:ℝ) • z.1 + z.2) by fun_prop),
      heat_eq (heat μ _ _)]
    simp only [one_smul]
  rw [he, heat_comp _ _ _ (d_pos b).le (by norm_num), inv_pow, sq_sqrt b.q_pos.le,
    div_eq_inv_mul]

theorem high_degrade (hi : Integrable (fun z => ‖z‖^2) μ) (hh : b.highNoise ≤ 2) :
    AngleBridge.terminal μ ≤ highLoss μ b := by
  let a := √b.q / √(exp 1*b.ell)
  have he := mul_pos (exp_pos 1) b.ell_pos
  have hq := b.q_pos
  have hd := d_pos b
  have ha : a^2 = b.q/(exp 1*b.ell) := by
    unfold a
    rw [div_pow, sq_sqrt hq.le, sq_sqrt he.le]
  have hs : a*((√b.q)⁻¹ * √(exp 1*b.ell)) = 1 := by
    unfold a
    have := sqrt_pos.mpr hq
    have := sqrt_pos.mpr he
    field_simp
  have ht : a^2*(b.d/b.q+1.6)+(2-b.highNoise) = 2 := by
    rw [ha, Heats.highNoise]
    field_simp
    ring
  have hb : a^2*2.6+(2-b.highNoise) = 3 := by
    have hx : b.q = exp 1*b.ell+b.d := by unfold Heats.q Heats.ell Heats.d; ring
    rw [ha, Heats.highNoise]
    field_simp
    rw [hx]
    have := b.ell_pos
    field_simp
    ring
  have hpos : 0 < b.d/b.q+1.6 := by positivity
  have hg : normal n 2.6 = GaussianList.gaussian (Space n) 2.6 :=
    (GaussianList.gaussian_eq_map _ (by norm_num)).symm
  have hf : klDiv (heat (highWord μ b) 1 1.6) (normal n 2.6) ≠ ∞ := by
    rw [high_read, hg, kl_heat _ _ hpos (by norm_num)]
    exact (kl_unit hi _ (div_pos (by norm_num) hpos)).1
  have h := heat_contract (heat (highWord μ b) 1 1.6) (normal n 2.6) a (2-b.highNoise)
  rw [high_read, heat_comp _ _ _ hpos.le (sub_nonneg.mpr hh), hs, ht,
    heat_normal _ (by norm_num) (sub_nonneg.mpr hh), hb, ← high_read] at h
  have heq : GaussianList.gaussian (Space n) 3 = normal n 3 :=
    GaussianList.gaussian_eq_map _ (by norm_num)
  change 2 * (klDiv (heat μ 1 2) (GaussianList.gaussian (Space n) 3)).toReal ≤ _
  rw [heq]
  exact mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hf h) zero_le_two

end Six.MeanDegrade
