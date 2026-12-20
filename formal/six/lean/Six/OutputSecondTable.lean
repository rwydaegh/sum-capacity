import Six.OutputSecondPosterior
import Six.OutputSecondFrame
import Six.PilotSeed
import Six.PilotDeviation

/-! Average the conditional entropy of the full clean part against
the pilot and the measured finite label. The conditioning variables
may include additional observations with the same posterior. -/

noncomputable section
namespace Six.OutputSecond

open Letters Letters.Channel Letters.Entropy Letters.ShiftLaw
  MeasureTheory ProbabilityTheory InformationTheory Label PilotCharge Comparison Real
open scoped ENNReal ProbabilityTheory

variable {n : ℕ} (x : Word n) (k : Constants) (d : Design x) (s : Labels x k d)
    (hw : Measurable (fun y => (s y).weight.prob)) (hp : Measurable (fun y a => ((s y).post a).prob))

def tagLaw := (law x k d) ⊗ₘ PilotSeed.weightKernel s hw

instance tagLaw_probability : IsProbabilityMeasure (tagLaw x k d s hw) := by
  unfold tagLaw
  infer_instance

def tagged (u : Tag x d) := ResidualPair.word ((s u.1).post u.2) d.symbol

include hp in
theorem tag_measurable :
    Measurable (fun z : Tag x d => ((s z.1).post z.2).prob) :=
  measurable_from_prod_countable_left fun i => (measurable_pi_apply i).comp hp

theorem tagged_entropy (u : Tag x d) :
    (tagged x k d s u).H 1 =
      2 * entropy ((s u.1).post u.2) d.symbol - d.dimV * (1 + log (2 * π)) := by
  let p := (s u.1).post u.2
  have he : units (√(1:ℝ)) (center p d.symbol) = center p d.symbol := by
    funext i
    simp [units]
  rw [Word.H_eq _ one_pos]
  change 2 * entropy p (units (√(1:ℝ)) (center p d.symbol)) + d.dimV * log 1 -
    d.dimV * (1 + log (2 * π)) = _
  rw [he,log_one,mul_zero,add_zero]
  exact congrArg (fun z => 2 * z - d.dimV * (1 + log (2 * π)))
    (entropy_sub p d.symbol (∑ i, p.prob i • d.symbol i))

include hp in
theorem tagged_average :
    Integrable (fun z => (tagged x k d s z).H 1) (tagLaw x k d s hw) ∧
    (∫ z, (tagged x k d s z).H 1 ∂tagLaw x k d s hw) =
      ∫ y, postH x k d s y ∂law x k d := by
  let f (p : Fin d.count → ℝ) :=
    2 * gaussian d.symbol p - d.dimV * (1 + log (2 * π))
  have hf : ContinuousOn f (FiniteLabels.laws (Fin d.count)) :=
    (continuousOn_const.mul (FiniteLabels.continuousOn_entropy d.symbol)).sub continuousOn_const
  have hi : Integrable (fun z => (tagged x k d s z).H 1) (tagLaw x k d s hw) := by
    simp_rw [tagged_entropy]
    simpa only [f,gaussian_eq] using integrable_posterior (tagLaw x k d s hw)
      (fun z : Tag x d => (s z.1).post z.2) (tag_measurable x k d s hp) hf
  refine ⟨hi,?_⟩
  unfold tagLaw at hi ⊢
  rw [Measure.integral_compProd hi]
  apply integral_congr_ae
  filter_upwards with y
  change (∫ a, (tagged x k d s (y,a)).H 1 ∂(s y).weight.dist) = _
  simp only [Law.integral_dist,tagged_entropy,postH,smul_eq_mul]

variable {Ω U : Type} [MeasurableSpace Ω] [MeasurableSpace U] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {S : Ω → U} {X : Ω → Space d.dimV}
    {D : U → Space d.dimV} {T : U → Tag x d}

include hp in
theorem clean_posterior (hs : Measurable S) (hx : Measurable X) (hd : Measurable D)
    (hx' : MemLp X 2 μ) (hd' : MemLp (D ∘ S) 2 μ)
    (hk : conditionalKL μ X S 1 ≠ ∞)
    (ht : MeasurePreserving T (μ.map S) (tagLaw x k d s hw))
    (hpost : ∀ᵐ z ∂μ.map S,
      condDistrib (fun ω => X ω + D (S ω)) S μ z = (tagged x k d s (T z)).law 1) :
    conditionalH μ X S 1 = ∫ y, postH x k d s y ∂law x k d := by
  have hh := conditionalH_translate one_pos one_pos hs hx hd hx' hd' hk
  have hf := conditionalKL_translate_finite one_pos one_pos hs hx hd hx' hd' hk
  have he := (posterior_entropy μ (tagged x k d s ∘ T) one_pos one_pos hs
    (hx.add (hd.comp hs)) (hx'.add hd') hf hpost).2
  obtain ⟨hi,hi'⟩ := tagged_average x k d s hw hp
  exact hh.symm.trans (he.trans ((ht.hasLaw.integral_comp hi.aestronglyMeasurable).trans hi'))

end Six.OutputSecond
