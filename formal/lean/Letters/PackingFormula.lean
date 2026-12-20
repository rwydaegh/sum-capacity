import Letters.PackingLaw

/-! The two one-block laws have densities against the same candidate
distribution times volume. Reordering the finite draws exposes the
conditional law of the channel output for every candidate. -/

noncomputable section

namespace Letters.Packing

open MeasureTheory ProbabilityTheory Channel Entropy Finset
open scoped ENNReal

variable {n : ℕ} (u v : Sender n)

private theorem expectation {I : Type} [Fintype I] [MeasurableSpace I]
    [MeasurableSingletonClass I] (p : Law I) (f : I → ℝ≥0∞) :
    (∫⁻ i, f i ∂p.dist) = ∑ i, ENNReal.ofReal (p.prob i) * f i := by
  simp only [Law.dist, lintegral_sum_measure, lintegral_smul_measure, lintegral_dirac,
    tsum_fintype, smul_eq_mul]

private theorem pair {I J : Type} [Fintype I] [MeasurableSpace I]
    [MeasurableSingletonClass I] [Fintype J] [MeasurableSpace J] [MeasurableSingletonClass J]
    (p : Law I) (q : Law J) (f : I × J → ℝ≥0∞) :
    (∫⁻ z, f z ∂p.dist.prod q.dist) = ∑ i, ENNReal.ofReal (p.prob i) *
      ∑ j, ENNReal.ofReal (q.prob j) * f (i,j) := by
  rw [lintegral_prod _ (measurable_of_finite _).aemeasurable]
  simp only [expectation]

private theorem pdf_meas {I : Type} [Fintype I] (p : Law I) (x : I → Space n) :
    Measurable (pdf p x) := by
  apply Continuous.measurable
  change Continuous (fun y => ∑ i, atom p x i y)
  exact continuous_finsetSum _ fun i _ => by unfold atom Score.component; fun_prop

theorem numerator_meas (a : ℝ) : Measurable (numerator u v a) :=
  measurable_from_prod_countable_right fun d => (pdf_meas (v.q d.2) (a • v.X)).comp
    (measurable_id.sub_const (u.X d.1.2))

theorem denominator_meas (a : ℝ) (s t : Bool) : Measurable (denominator u v a s t) :=
  measurable_from_prod_countable_right fun d =>
    pdf_meas (ShiftLaw.mix (u.selected s d.1.1) (v.selected t d.2))
      (fun ij => u.X ij.1 + a • v.X ij.2)

private theorem translated (x : Space n) (f : Space n → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ y, ENNReal.ofReal (GaussianList.pdf 1 (y - x)) * f y) =
      ∫⁻ z, f (x + z) ∂stdGaussian (Space n) := by
  have hg : Measurable (fun z => f (x + z)) := hf.comp (measurable_const.add measurable_id)
  rw [← GaussianList.gaussian_one, GaussianList.gaussian, Empirical.output,
    lintegral_withDensity_eq_lintegral_mul _ (GaussianList.continuous_pdf 1).measurable.ennreal_ofReal hg]
  simpa only [add_sub_cancel_left, Pi.mul_apply] using
    (lintegral_add_left_eq_self (μ := (volume : Measure (Space n)))
      (fun y => ENNReal.ofReal (GaussianList.pdf 1 (y - x)) * f y) x).symm

private theorem mixture {I : Type} [Fintype I] (p : Law I) (x : I → Space n)
    (f : Space n → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ y, ENNReal.ofReal (pdf p x y) * f y) =
      ∑ i, ENNReal.ofReal (p.prob i) * ∫⁻ z, f (x i + z) ∂stdGaussian (Space n) := by
  change (∫⁻ y, ENNReal.ofReal (∑ i, atom p x i y) * f y) = _
  simp_rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => atom_nonneg p x i _), sum_mul]
  have hm (i) : Measurable (atom p x i) := by
    apply Continuous.measurable
    unfold atom Score.component
    fun_prop
  erw [lintegral_finsetSum _ (fun i _ => (hm i).ennreal_ofReal.mul hf)]
  refine sum_congr rfl fun i _ => ?_
  change (∫⁻ y, ENNReal.ofReal (atom p x i y) * f y) = _
  simp_rw [GaussianBlock.atom_eq, ENNReal.ofReal_mul (p.nonneg i), mul_assoc]
  have ht : Measurable (fun y => ENNReal.ofReal (GaussianList.pdf 1 (y - x i)) * f y) :=
    ((GaussianList.continuous_pdf (E := Space n) 1).measurable.comp
      (measurable_id.sub_const (x i))).ennreal_ofReal.mul hf
  rw [lintegral_const_mul _ ht, translated (x i) _ hf]

private theorem numerator_pdf (a : ℝ) (d : (u.W × u.I) × v.W) (y : Space n) :
    numerator u v a (d,y) = pdf (v.q d.2) (fun j => u.X d.1.2 + a • v.X j) y := by
  change (∑ j, atom (v.q d.2) (a • v.X) j (y - u.X d.1.2)) =
    ∑ j, atom (v.q d.2) (fun j => u.X d.1.2 + a • v.X j) j y
  simp only [GaussianBlock.atom_eq, Pi.smul_apply, sub_add_eq_sub_sub]

/-- For the correct tuple only the other sender's input index is hidden. -/
theorem truth_density (a : ℝ) :
    truth u v a = ((u.joint.dist.prod v.r.dist).prod volume).withDensity
      (fun p : Sample u v => ENNReal.ofReal (numerator u v a p)) := by
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  have h₁ : Measurable (fun z => f (transmit u v a z)) := hf.comp (measurable_transmit _ _ _)
  have h₂ : Measurable (fun p => ENNReal.ofReal (numerator u v a p) * f p) :=
    (numerator_meas u v a).ennreal_ofReal.mul hf
  erw [truth, lintegral_map hf (measurable_transmit _ _ _), lintegral_prod _ h₁.aemeasurable,
    lintegral_withDensity_eq_lintegral_mul _ (numerator_meas u v a).ennreal_ofReal hf,
    lintegral_prod _ h₂.aemeasurable, pair, pair]
  refine sum_congr rfl fun i _ => congrArg (ENNReal.ofReal (u.joint.prob i) * ·) ?_
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun l _ => ?_
  have hm : Measurable (fun y => f ((i,l),y)) := hf.comp measurable_prodMk_left
  simp only [numerator_pdf, mixture (v.q l) _ _ hm, Sender.joint,
    ENNReal.ofReal_mul (v.r.nonneg _), mul_assoc, mul_sum, transmit]

/-- Every wrong pair sees the conditional input laws selected by its
pattern of correct common indices. -/
theorem wrong_density (a : ℝ) (s t : Bool) :
    wrong u v a s t = ((u.joint.dist.prod v.r.dist).prod volume).withDensity
      (fun p : Sample u v => ENNReal.ofReal (denominator u v a s t p)) := by
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  have h₁ : Measurable (fun z => f (compete u v a z)) := hf.comp (measurable_compete _ _ _)
  have h₂ : Measurable (fun p => ENNReal.ofReal (denominator u v a s t p) * f p) :=
    (denominator_meas u v a s t).ennreal_ofReal.mul hf
  erw [wrong, lintegral_map hf (measurable_compete _ _ _), lintegral_prod _ h₁.aemeasurable,
    lintegral_withDensity_eq_lintegral_mul _ (denominator_meas u v a s t).ennreal_ofReal hf,
    lintegral_prod _ h₂.aemeasurable, pair, pair]
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  simp only [Fintype.sum_prod_type, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun l _ => ?_
  have hm : Measurable (fun y => f ((i,l),y)) := hf.comp measurable_prodMk_left
  unfold denominator
  rw [mixture (ShiftLaw.mix (u.selected s i.1) (v.selected t l))
    (fun ij => u.X ij.1 + a • v.X ij.2) _ hm]
  simp only [Fintype.sum_prod_type, own, other, ShiftLaw.mix,
    ENNReal.ofReal_mul (u.joint.nonneg _), ENNReal.ofReal_mul (v.r.nonneg _),
    ENNReal.ofReal_mul ((u.selected s i.1).nonneg _), mul_sum, compete]
  refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  ac_rfl

end Letters.Packing
