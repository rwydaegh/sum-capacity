import Letters.GaussianBlock
import Letters.GaussianChannel
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing

/-! An upper bound for the joint information at the target correlation.
The two projections separate the signals, but their noises remain correlated.
The product of the two marginal densities gives a comparison density after
accounting for the change in volume. -/

noncomputable section

namespace Letters.TargetUpper

open MeasureTheory Entropy InformationDerivative TwoObservations Real
open ShiftLaw (mix)
open scoped ENNReal

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {n : ℕ}

open GaussianBlock (V)

private def split (w : Pair.Space n) : V n × V n :=
  (WithLp.toLp 2 (fun i => w (.inl i)), WithLp.toLp 2 (fun i => w (.inr i)))

private theorem split_volume :
    MeasurePreserving (split (n := n)) volume (volume.prod volume) := by
  have h := (volume_measurePreserving_sumPiEquivProdPi (fun _ : Fin n ⊕ Fin n => ℝ)).comp
    (PiLp.volume_preserving_ofLp (Fin n ⊕ Fin n))
  exact ((PiLp.volume_preserving_toLp (Fin n)).prod
    (PiLp.volume_preserving_toLp (Fin n))).comp h

/-- After scaling the blocks by 2d and c, a shear and a subtraction
give the sum and difference of the blocks scaled by d and c. -/
private def shear (w : V n × V n) : V n × V n :=
  ((1/2 : ℝ) • w.1 + w.2, w.1 - ((1/2 : ℝ) • w.1 + w.2))

private theorem shear_volume :
    MeasurePreserving (shear (n := n)) (volume.prod volume) (volume.prod volume) := by
  have hs : MeasurePreserving (fun w : V n × V n => (w.1, (1/2 : ℝ) • w.1 + w.2))
      (volume.prod volume) (volume.prod volume) := by
    refine MeasurePreserving.skew_product (g := fun x y => (1/2 : ℝ) • x + y)
      (MeasurePreserving.id volume) ?_ ?_
    · change Measurable (fun w : V n × V n => (1/2 : ℝ) • w.1 + w.2)
      fun_prop
    · exact ae_of_all _ fun _ => map_add_left_eq_self volume _
  exact Measure.measurePreserving_swap.comp ((measurePreserving_sub_prod volume volume).comp hs)

private def scale (a b : ℝ) : V n × V n → V n × V n :=
  Prod.map (a • ·) (b • ·)

private theorem measurable_scale (a b : ℝ) : Measurable (scale (n := n) a b) := by
  unfold scale
  fun_prop

private theorem scale_volume {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (volume.prod volume).map (scale (n := n) a b) =
      ENNReal.ofReal ((a * b) ^ n)⁻¹ • (volume.prod volume) := by
  have h₁ : Measurable (fun z : V n => a • z) := by fun_prop
  have h₂ : Measurable (fun z : V n => b • z) := by fun_prop
  rw [scale, ← Measure.map_prod_map _ _ h₁ h₂, Measure.map_addHaar_smul volume ha.ne',
    Measure.map_addHaar_smul volume hb.ne', Measure.prod_smul_left, Measure.prod_smul_right,
    smul_smul, ← ENNReal.ofReal_mul (abs_nonneg _)]
  simp only [V, finrank_euclideanSpace_fin, abs_of_pos (show 0 < (a ^ n)⁻¹ by positivity),
    abs_of_pos (show 0 < (b ^ n)⁻¹ by positivity), mul_pow, mul_inv]

private def transform (a b : ℝ) : Pair.Space n → V n × V n :=
  shear ∘ scale (2 * a) b ∘ split

private theorem transform_volume {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    volume.map (transform (n := n) a b) =
      ENNReal.ofReal ((2 * a * b) ^ n)⁻¹ • (volume.prod volume) := by
  rw [transform, ← Measure.map_map shear_volume.measurable
      ((measurable_scale _ _).comp split_volume.measurable),
    ← Measure.map_map (measurable_scale _ _) split_volume.measurable, split_volume.map_eq,
    scale_volume (by positivity) hb, Measure.map_smul _ shear_volume.measurable.aemeasurable,
    shear_volume.map_eq]

open GaussianBlock (project measurable_project output_map)

private theorem projected_volume {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    volume.map (fun w : Pair.Space n => (project a b w, project a (-b) w)) =
      ENNReal.ofReal ((2 * a * b) ^ n)⁻¹ • (volume.prod volume) := by
  rw [← transform_volume ha hb]
  congr 1
  funext w
  ext i <;> simp [transform, shear, scale, split, project] <;> ring

private theorem density_measurable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] (p : Law ι) (x : ι → E) : Measurable (pdf p x) := by
  apply Continuous.measurable
  change Continuous (fun y => ∑ i, atom p x i y)
  exact continuous_finsetSum _ fun i _ => by unfold atom Score.component; fun_prop

variable (p : Law ι) (q : Law κ) (A : ι → V n) (B : κ → V n)

private def reference (a b : ℝ) (w : Pair.Space n) : ℝ :=
  (2 * a * b) ^ n * (pdf p A (project a b w) * pdf q B (project a (-b) w))

private theorem reference_integral {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∫ w, reference p q A B a b w) = 1 := by
  have hm := (measurable_project (n := n) a b).prodMk (measurable_project a (-b))
  have hf : Measurable (fun z : V n × V n => pdf p A z.1 * pdf q B z.2) :=
    ((density_measurable p A).comp measurable_fst).mul
      ((density_measurable q B).comp measurable_snd)
  unfold reference
  rw [integral_const_mul, ← integral_map hm.aemeasurable hf.aestronglyMeasurable,
    projected_volume ha hb, integral_smul_measure, ENNReal.toReal_ofReal (by positivity),
    smul_eq_mul, integral_prod_mul, integral_pdf, integral_pdf, one_mul, mul_one,
    mul_inv_cancel₀ (by positivity)]

section CrossEntropy

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private theorem marginal_loss {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    (x : ι → E) {μ : Measure F} {f : F → E}
    (hf : Measurable f) (hm : μ.map f = output p x) :
    Integrable (fun w => Entropy.loss p x (f w)) μ ∧
      (∫ w, Entropy.loss p x (f w) ∂μ) = entropy p x := by
  have hl : Measurable (Entropy.loss p x) := (density_measurable p x).log.neg
  constructor
  · change Integrable (Entropy.loss p x ∘ f) μ
    rw [← integrable_map_measure hl.aestronglyMeasurable hf.aemeasurable, hm,
      integrable_output]
    exact integrable_pdf_loss p x x
  · rw [← integral_map hf.aemeasurable hl.aestronglyMeasurable, hm, integral_output]
    rfl

private theorem entropy_zero (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    entropy p (0 : ι → E) =
      (Module.finrank ℝ E : ℝ) / 2 * (1 + log (2 * Real.pi)) := by
  have he : pdf p (0 : ι → E) = GaussianList.pdf 1 := by
    funext y
    change (∑ i, atom p (0 : ι → E) i y) = _
    simp only [GaussianBlock.atom_eq, Pi.zero_apply, sub_zero, ← Finset.sum_mul, p.total, one_mul]
  unfold entropy Entropy.loss
  rw [he, GaussianChannel.gaussian_entropy E one_pos, mul_one]

private theorem output_left (x : ι → E) :
    output (mix p q) (fun ij => x ij.1) = output p x := by
  have he : pdf (mix p q) (fun ij => x ij.1) = pdf p x := by
    funext y
    change (∑ ij, atom (mix p q) (fun ij => x ij.1) ij y) = ∑ i, atom p x i y
    simp only [Fintype.sum_prod_type, GaussianBlock.atom_eq, mix, ← Finset.sum_mul,
      ← Finset.mul_sum, q.total, mul_one]
  rw [output, output, he]

private theorem output_right (x : κ → E) :
    output (mix p q) (fun ij => x ij.2) = output q x := by
  have he : pdf (mix p q) (fun ij => x ij.2) = pdf q x := by
    funext y
    change (∑ ij, atom (mix p q) (fun ij => x ij.2) ij y) = ∑ i, atom q x i y
    simp only [Fintype.sum_prod_type, GaussianBlock.atom_eq, mix, mul_assoc,
      ← Finset.mul_sum, ← Finset.sum_mul, p.total, one_mul]
  rw [output, output, he]

end CrossEntropy


private theorem reference_log {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (w : Pair.Space n) :
    -log (reference p q A B a b w) =
      Entropy.loss p A (project a b w) + Entropy.loss q B (project a (-b) w) -
        (n : ℝ) * log (2 * a * b) := by
  unfold reference Entropy.loss
  rw [log_mul (by positivity) (mul_ne_zero (pdf_pos _ _ _).ne' (pdf_pos _ _ _).ne'),
    log_mul (pdf_pos _ _ _).ne' (pdf_pos _ _ _).ne', log_pow]
  ring

private theorem reference_cross {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {μ : Measure (Pair.Space n)} [IsProbabilityMeasure μ]
    (h₁ : μ.map (project a b) = output p A) (h₂ : μ.map (project a (-b)) = output q B) :
    Integrable (fun w => -log (reference p q A B a b w)) μ ∧
      (∫ w, -log (reference p q A B a b w) ∂μ) =
        entropy p A + entropy q B - (n : ℝ) * log (2 * a * b) := by
  obtain ⟨hl, he⟩ := marginal_loss p A (measurable_project _ _) h₁
  obtain ⟨hr, hf⟩ := marginal_loss q B (measurable_project _ _) h₂
  simp_rw [reference_log p q A B ha hb]
  constructor
  · exact (hl.add hr).sub (integrable_const _)
  · rw [integral_sub (hl.fun_add hr) (integrable_const _), integral_add hl hr,
      integral_const, probReal_univ, one_smul, he, hf]

private def centers (r : ℝ) :=
  blocks (fun i => ⇑(A i)) (fun j => ⇑(B j)) (1 + r, 1 - r)

private theorem det_eq {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    2 * d r * c r = √(1 - r^2) := by
  rw [show 1 - r ^ 2 = (1 - r) * (1 + r) by ring, sqrt_mul (by linarith [hr.2])]
  unfold c d
  field_simp
  rw [sq_sqrt (by norm_num)]
  ring

omit [Fintype ι] [Fintype κ] in
private theorem projected_centers {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    project (d r) (c r) ∘ centers A B r = (fun ij => √(1-r^2) • A ij.1) ∧
    project (d r) (-c r) ∘ centers A B r = (fun ij => √(1-r^2) • B ij.2) := by
  rw [← det_eq hr]
  constructor <;> funext ij <;> ext i <;> simp [centers, project, blocks, c, d] <;> ring

private theorem marginals {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    (output (mix p q) (centers A B r)).map (project (d r) (c r)) =
      output p (√(1 - r^2) • A) ∧
    (output (mix p q) (centers A B r)).map (project (d r) (-c r)) =
      output q (√(1 - r^2) • B) := by
  have hh := (rotation (r := r) ⟨hr.1, hr.2.le⟩).1
  obtain ⟨hl, hu⟩ := projected_centers A B hr
  constructor
  · rw [output_map _ _ (show d r ^ 2 + c r ^ 2 = 1 by linarith), hl]
    exact output_left p q (√(1 - r^2) • A)
  · rw [output_map _ _ (show d r ^ 2 + (-c r) ^ 2 = 1 by linarith), hu]
    exact output_right p q (√(1 - r^2) • B)

private theorem positive {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    0 < d r ∧ 0 < c r := by
  have h₁ : 0 < 1 - r := sub_pos.mpr hr.2
  have h₂ : 0 < 1 + r := by linarith [hr.1]
  unfold c d
  constructor <;> positivity

private theorem difference {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    entropy p (√(1 - r^2) • A) + entropy q (√(1 - r^2) • B) -
      (n : ℝ) * log (2 * d r * c r) - entropy (mix p q) (centers A B r) =
    information p A (1 - r^2) + information q B (1 - r^2) -
      (n : ℝ) / 2 * log (1 - r^2) -
        path (joint p q (fun i => ⇑(A i)) (fun j => ⇑(B j))) r := by
  have h : 0 < 1 - r^2 := by nlinarith [hr.1, hr.2]
  rw [det_eq hr, log_sqrt h.le]
  unfold information path joint centers
  rw [entropy_zero p, entropy_zero q, entropy_zero (mix p q)]
  simp only [Pair.Space, V, finrank_euclideanSpace, Fintype.card_sum, Fintype.card_fin,
    Nat.cast_add]
  ring

open InformationTheory

private theorem ref_map {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (Empirical.output volume (reference p q A B a b)).map
      (fun w => (project a b w, project a (-b) w)) = (output p A).prod (output q B) := by
  let T := fun w : Pair.Space n => (project a b w, project a (-b) w)
  have ht : Measurable T := (measurable_project _ _).prodMk (measurable_project _ _)
  let f := fun z : V n × V n => ENNReal.ofReal (pdf p A z.1) * ENNReal.ofReal (pdf q B z.2)
  have hf : Measurable f := ((density_measurable p A).ennreal_ofReal.comp measurable_fst).mul
    ((density_measurable q B).ennreal_ofReal.comp measurable_snd)
  let J := (2 * a * b) ^ n
  have hj : 0 < J := by unfold J; positivity
  have he : (Empirical.output volume (reference p q A B a b)).map T =
      (volume.map T).withDensity (ENNReal.ofReal J • f) := by
    ext s hs
    rw [Measure.map_apply ht hs, Empirical.output, withDensity_apply _ (ht hs),
      withDensity_apply _ hs, setLIntegral_map hs (hf.const_smul _) ht]
    apply lintegral_congr
    intro w
    change ENNReal.ofReal (J * (pdf p A (project a b w) * pdf q B (project a (-b) w))) =
      ENNReal.ofReal J * f (T w)
    rw [ENNReal.ofReal_mul hj.le, ENNReal.ofReal_mul (pdf_pos _ _ _).le]
  change (Empirical.output volume (reference p q A B a b)).map T = _
  rw [he, show volume.map T = ENNReal.ofReal J⁻¹ • (volume.prod volume) from
    projected_volume ha hb, withDensity_smul_measure, withDensity_smul _ hf,
    smul_smul, ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ hj.ne',
    ENNReal.ofReal_one, one_smul, output, output, Empirical.output, Empirical.output,
    prod_withDensity (density_measurable p A).ennreal_ofReal (density_measurable q B).ennreal_ofReal]

private def undo (a b : ℝ) (z : V n × V n) : Pair.Space n :=
  WithLp.toLp 2 (Sum.elim (fun i => (z.1 i + z.2 i) / (2 * a))
    (fun i => (z.1 i - z.2 i) / (2 * b)))

private theorem undo_projection {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Function.LeftInverse (undo (n := n) a b) (fun w => (project a b w, project a (-b) w)) := by
  intro w
  ext i
  cases i <;> simp [undo, project] <;> field_simp <;> ring

private theorem kl_projection {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (μ ν : Measure (Pair.Space n)) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    let T := fun w : Pair.Space n => (project a b w, project a (-b) w)
    klDiv (μ.map T) (ν.map T) = klDiv μ ν := by
  intro T
  have hf : Measurable T := (measurable_project _ _).prodMk (measurable_project _ _)
  have hg : Measurable (undo (n := n) a b) := by
    apply Continuous.measurable
    unfold undo
    refine (PiLp.continuous_toLp 2 (fun _ : Fin n ⊕ Fin n => ℝ)).comp (continuous_pi ?_)
    intro i
    cases i <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> fun_prop
  refine le_antisymm (klDiv_map_le μ ν hf) ?_
  have h := klDiv_map_le (μ.map T) (ν.map T) hg
  have he : undo (n := n) a b ∘ T = id := (undo_projection ha hb).id
  rwa [Measure.map_map hg hf, Measure.map_map hg hf, he, Measure.map_id, Measure.map_id] at h

private theorem divergence {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (z : ι → E) {f : E → ℝ}
    (hf : Measurable f) (hp : ∀ w, 0 < f w) (hn : (∫ w, f w) = 1)
    (hi : Integrable (fun w => -log (f w)) (output p z)) :
    klDiv (output p z) (Empirical.output volume f) ≠ ∞ ∧
    (klDiv (output p z) (Empirical.output volume f)).toReal =
      (∫ w, -log (f w) ∂output p z) - entropy p z := by
  let : IsProbabilityMeasure (output p z) := output_probability _ _
  let : IsProbabilityMeasure (Empirical.output volume f) :=
    Empirical.output_probability (fun w => (hp w).le) hn
  have ha : output p z ≪ volume := withDensity_absolutelyContinuous _ _
  have hnz : ∀ᵐ w : E, ENNReal.ofReal (f w) ≠ 0 :=
    ae_of_all _ fun w => (ENNReal.ofReal_pos.mpr (hp w)).ne'
  have hac : output p z ≪ Empirical.output volume f :=
    ha.trans (withDensity_absolutelyContinuous' hf.ennreal_ofReal.aemeasurable hnz)
  have he : llr (output p z) (Empirical.output volume f) =ᵐ[output p z]
      fun w => -log (f w) - Entropy.loss p z w := by
    apply ha.ae_le
    filter_upwards [Measure.rnDeriv_withDensity volume (density_measurable p z).ennreal_ofReal,
      Measure.rnDeriv_withDensity_right (output p z) volume hf.ennreal_ofReal.aemeasurable
        hnz (ae_of_all _ fun _ => ENNReal.ofReal_ne_top)] with w hw hw'
    change log (((output p z).rnDeriv
      (volume.withDensity (fun y => ENNReal.ofReal (f y))) w).toReal) = _
    change (output p z).rnDeriv volume w = _ at hw
    rw [hw', hw, ENNReal.toReal_mul, ENNReal.toReal_inv,
      ENNReal.toReal_ofReal (hp w).le, ENNReal.toReal_ofReal (pdf_pos p z w).le,
      log_mul (inv_ne_zero (hp w).ne') (pdf_pos p z w).ne', log_inv, Entropy.loss, sub_neg_eq_add]
  have hl := (integrable_output p z (Entropy.loss p z)).mpr (integrable_pdf_loss p z z)
  constructor
  · exact klDiv_ne_top hac ((hi.sub hl).congr he.symm)
  · rw [toReal_klDiv_of_measure_eq hac (by simp), integral_congr_ae he,
      integral_sub hi hl, integral_output p z (Entropy.loss p z)]
    rfl

/-- The two projected observations, retaining their noise dependence. -/
def observed (p : Law ι) (q : Law κ)
    (A : ι → EuclideanSpace ℝ (Fin n)) (B : κ → EuclideanSpace ℝ (Fin n)) (r : ℝ) :=
  (output (mix p q) (blocks (fun i => ⇑(A i)) (fun j => ⇑(B j)) (1 + r, 1 - r))).map
    (fun w => (project (d r) (c r) w, project (d r) (-c r) w))

instance observed_probability (r : ℝ) : IsProbabilityMeasure (observed p q A B r) := by
  let : IsProbabilityMeasure (output (mix p q) (centers A B r)) := output_probability _ _
  exact (Measure.isProbabilityMeasure_map_iff
    ((measurable_project _ _).prodMk (measurable_project _ _)).aemeasurable).mpr this

theorem observed_marginals {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    (observed p q A B r).fst = output p (√(1 - r^2) • A) ∧
    (observed p q A B r).snd = output q (√(1 - r^2) • B) := by
  unfold observed
  rw [Measure.fst_map_prodMk (measurable_project _ _) (measurable_project _ _),
    Measure.snd_map_prodMk (measurable_project _ _) (measurable_project _ _)]
  exact marginals p q A B hr

/-- The gap in the upper bound equals the mutual information between the
two projected observations. This identity holds for any finite alphabets,
including zero-probability words. -/
theorem exact_kl (p : Law ι) (q : Law κ)
    (A : ι → EuclideanSpace ℝ (Fin n)) (B : κ → EuclideanSpace ℝ (Fin n))
    {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    let μ := observed p q A B r
    klDiv μ (μ.fst.prod μ.snd) ≠ ∞ ∧
      (klDiv μ (μ.fst.prod μ.snd)).toReal =
        information p A (1 - r^2) + information q B (1 - r^2) -
          (n : ℝ) / 2 * log (1 - r^2) -
            path (joint p q (fun i => ⇑(A i)) (fun j => ⇑(B j))) r := by
  let μ := output (mix p q) (centers A B r)
  let : IsProbabilityMeasure μ := output_probability _ _
  let X := √(1 - r^2) • A
  let Y := √(1 - r^2) • B
  let f := reference p q X Y (d r) (c r)
  obtain ⟨ha, hb⟩ := positive hr
  have hp (w : Pair.Space n) : 0 < f w :=
    mul_pos (by positivity) (mul_pos (pdf_pos _ _ _) (pdf_pos _ _ _))
  have hm : Measurable f := measurable_const.mul
    (((density_measurable p X).comp (measurable_project _ _)).mul
      ((density_measurable q Y).comp (measurable_project _ _)))
  have hn : (∫ w, f w) = 1 := reference_integral _ _ _ _ ha hb
  let : IsProbabilityMeasure (Empirical.output volume f) :=
    Empirical.output_probability (fun w => (hp w).le) hn
  obtain ⟨hl, hh⟩ := marginals p q A B hr
  obtain ⟨hi, he⟩ := reference_cross p q X Y ha hb hl hh
  have hk := divergence (mix p q) (centers A B r) hm hp hn hi
  have hdiv : klDiv (observed p q A B r)
      ((observed p q A B r).fst.prod (observed p q A B r).snd) =
      klDiv μ (Empirical.output volume f) := by
    obtain ⟨hs, ht⟩ := observed_marginals p q A B hr
    rw [hs, ht, ← ref_map _ _ _ _ ha hb]
    exact kl_projection ha hb μ (Empirical.output volume f)
  dsimp only
  rw [hdiv]
  exact ⟨hk.1, hk.2.trans ((congrArg (· - entropy (mix p q) (centers A B r)) he).trans
    (difference p q A B hr))⟩

/-- At the target correlation, the two projections isolate one signal
each. Their joint entropy is bounded above by the sum of their entropies. -/
theorem upper (p : Law ι) (q : Law κ)
    (A : ι → EuclideanSpace ℝ (Fin n)) (B : κ → EuclideanSpace ℝ (Fin n))
    {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    path (joint p q (fun i => ⇑(A i)) (fun j => ⇑(B j))) r ≤
      information p A (1 - r^2) + information q B (1 - r^2) -
        (n : ℝ) / 2 * log (1 - r^2) := by
  rw [← sub_nonneg, ← (exact_kl p q A B hr).2]
  exact ENNReal.toReal_nonneg

end Letters.TargetUpper
