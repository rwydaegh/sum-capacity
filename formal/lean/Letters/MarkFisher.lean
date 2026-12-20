import Letters.MarkGradient
import Letters.MarkEnergy
import Letters.Standard
import Letters.Scaling

/-! Fisher information of a marked Gaussian vector. The observations
are finite bit patterns. Each posterior density is normalized against
volume. We compute its score at the actual vector and realized pattern. -/
noncomputable section

namespace Letters.MarkFisher
open Real MeasureTheory ProbabilityTheory Finset Marks Ensemble GaussianList
open scoped InnerProductSpace

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def evidence (x b : ℝ) (e : ι → E) (bit : ι → Bool) : ℝ :=
  ∫ z, likelihood x b e bit z ∂stdGaussian E

def posterior (x b : ℝ) (e : ι → E) (bit : ι → Bool) (z : E) :=
  pdf 1 z * likelihood x b e bit z / evidence x b e bit

theorem likelihood_integrable (x b : ℝ) (e : ι → E) (bit : ι → Bool) :
    Integrable (likelihood x b e bit) (stdGaussian E) := by
  classical
  have hc : Continuous (likelihood x b e bit) := by
    refine continuous_finsetProd _ fun i _ => ?_
    have hm : Continuous fun z : E => mark x b ⟪e i, z⟫_ℝ := by
      unfold mark
      have ht : Continuous (fun z : E => 1 + exp (2*x*(b - ⟪e i, z⟫_ℝ))) := by fun_prop
      exact ht.inv₀ (fun z => (show (0:ℝ) < 1 +
        exp (2*x*(b - ⟪e i, z⟫_ℝ)) by positivity).ne')
    cases hh : bit i <;> simp only [bitProb, Bool.false_eq_true, ite_false, ite_true]
    · exact continuous_const.sub hm
    · exact hm
  refine (integrable_const (1:ℝ)).mono' hc.aestronglyMeasurable ?_
  filter_upwards with z
  rw [Real.norm_of_nonneg (likelihood_pos _ _ _ _ _).le]
  rw [← likelihood_sum x b e z]
  exact single_le_sum (f := fun a => likelihood x b e a z)
    (fun i _ => (likelihood_pos _ _ _ _ _).le) (mem_univ bit)

theorem evidence_pos (x b : ℝ) (e : ι → E) (bit : ι → Bool) :
    0 < evidence x b e bit := by
  rw [evidence, integral_pos_iff_support_of_nonneg
    (fun z => (likelihood_pos x b e bit z).le) (likelihood_integrable x b e bit)]
  have he : Function.support (likelihood x b e bit) = Set.univ :=
    Set.eq_univ_of_forall fun z => (likelihood_pos x b e bit z).ne'
  simp [he]

theorem normalized (x b : ℝ) (e : ι → E) (bit : ι → Bool) :
    (∫ z, posterior x b e bit z) = 1 := by
  unfold posterior
  rw [integral_div, ← integral_gaussian one_pos (likelihood x b e bit), gaussian_one]
  exact div_self (evidence_pos x b e bit).ne'

theorem score (x b : ℝ) (e : ι → E) (bit : ι → Bool) (z : E) :
    gradient (fun y => log (posterior x b e bit y)) z =
      -z + (2*x) • ∑ i, ((if bit i then 1 else 0) - mark x b ⟪e i, z⟫_ℝ) • e i := by
  have hp : 0 < mass E 1 := by unfold mass; positivity
  have hh (y : E) : log (posterior x b e bit y) =
      (-log (mass E 1) - log (evidence x b e bit)) - ‖y‖^2 / 2 + log (likelihood x b e bit y) := by
    rw [posterior, log_div (mul_pos (pdf_pos one_pos y) (likelihood_pos _ _ _ _ _)).ne'
      (evidence_pos _ _ _ _).ne', log_mul (pdf_pos one_pos y).ne' (likelihood_pos _ _ _ _ _).ne',
      GaussianList.pdf, log_div (exp_pos _).ne' hp.ne', log_exp]
    ring
  simp_rw [hh]
  exact score_gradient _ _ _ _ _ _

theorem second (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    (∫ z : E, ‖z‖^2 ∂stdGaussian E) = (Module.finrank ℝ E : ℝ) := by
  let e := stdOrthonormalBasis ℝ E
  have hh (i : Fin (Module.finrank ℝ E)) :
      (∫ z, ⟪e i, z⟫_ℝ^2 ∂stdGaussian E) = 1 := by
    have hu := variance_dual_stdGaussian (innerSL ℝ (e i))
    rw [variance_eq_integral (innerSL ℝ (e i)).continuous.aemeasurable,
      integral_strongDual_stdGaussian, innerSL_apply_norm, e.norm_eq_one, one_pow] at hu
    simpa only [sub_zero,innerSL_apply_apply] using hu
  have hi (i : Fin (Module.finrank ℝ E)) :
      Integrable (fun z => ⟪e i, z⟫_ℝ^2) (stdGaussian E) := by
    by_contra h
    exact zero_ne_one ((integral_undef h).symm.trans (hh i))
  simp_rw [← e.sum_sq_inner_right]
  rw [integral_finsetSum univ fun i _ => hi i]
  simp [hh]

def bits (x b : ℝ) (e : ι → E) (z : E) (u : ι → ℝ) (i : ι) : Bool :=
  decide (u i < mark x b ⟪e i, z⟫_ℝ)

def energy (x b : ℝ) (e : ι → E) (z : E) : ℝ :=
  ∫ u, ‖gradient (fun y => log (posterior x b e (bits x b e z u) y)) z‖^2 ∂draws ι

def fisher (x b : ℝ) (e : ι → E) : ℝ :=
  (∫ z, energy x b e z ∂stdGaussian E) / Module.finrank ℝ E

theorem energy_eq (x b : ℝ) (e : ι → E) (he : ∀ i, ‖e i‖ = 1) (z : E) :
    energy x b e z = ‖z‖^2 + (2*x)^2 *
      ∑ i, mark x b ⟪e i, z⟫_ℝ * (1 - mark x b ⟪e i, z⟫_ℝ) := by
  simpa only [energy, score, bits, decide_eq_true_eq] using score_energy x b e he z

theorem fisher_eq (x b : ℝ) (e : ι → E) (he : ∀ i, ‖e i‖ = 1)
    (hn : 0 < Module.finrank ℝ E) :
    fisher x b e = 1 + (2*x)^2 * Fintype.card ι / Module.finrank ℝ E *
      ∫ z, mark x b z * (1 - mark x b z) ∂gaussianReal 0 1 := by
  let V (t : ℝ) := mark x b t * (1 - mark x b t)
  have hi : Integrable V (gaussianReal 0 1) := by
    have hm := mark_integrable x b
    refine hm.mono' (hm.aestronglyMeasurable.mul
      (aestronglyMeasurable_const.sub hm.aestronglyMeasurable)) ?_
    filter_upwards with t
    have hp := (mark_pos x b t).le
    rw [Real.norm_of_nonneg (show 0 ≤ V t from mul_nonneg hp (sub_nonneg.mpr (mark_le_one _ _ _)))]
    exact mul_le_of_le_one_right hp (sub_le_self _ hp)
  have hl (i : ι) : HasLaw (fun z => ⟪e i, z⟫_ℝ) (gaussianReal 0 1) (stdGaussian E) :=
    Projection.fixed (he i) HasLaw.id
  have hu (i : ι) : Integrable (fun z => V ⟪e i, z⟫_ℝ) (stdGaussian E) := (hl i).integrable_comp hi
  have hm (i : ι) : (∫ z, V ⟪e i, z⟫_ℝ ∂stdGaussian E) = ∫ t, V t ∂gaussianReal 0 1 :=
    (hl i).integral_comp hi.aestronglyMeasurable
  have hz : Integrable (fun z : E => ‖z‖^2) (stdGaussian E) := by
    by_contra h
    exact (show (0:ℝ) < Module.finrank ℝ E by positivity).ne ((integral_undef h).symm.trans (second E))
  unfold fisher
  simp_rw [energy_eq x b e he]
  change (∫ z, ‖z‖^2 + (2*x)^2 * ∑ i, V ⟪e i, z⟫_ℝ ∂stdGaussian E) / _ = _
  rw [integral_add hz ((integrable_finsetSum univ fun i _ => hu i).const_mul _),
    integral_const_mul, integral_finsetSum univ (fun i _ => hu i), second]
  simp only [hm, sum_const, card_univ, nsmul_eq_mul, V]
  field_simp

theorem bounded {x β : ℝ} (e : ι → E) (he : ∀ i, ‖e i‖ = 1)
    (hn : 0 < Module.finrank ℝ E) (h : Detection.Large β x (Module.finrank ℝ E))
    (hM : (Fintype.card ι : ℝ) / Module.finrank ℝ E = exp (β*x)) :
    fisher x (Detection.threshold β x) e ≤ 1 + 4 / x := by
  rw [fisher_eq _ _ _ he hn, mul_div_assoc, hM, show (2*x)^2 = 4*x^2 by ring]
  exact add_le_add le_rfl (Detection.fisher h)

end Letters.MarkFisher
