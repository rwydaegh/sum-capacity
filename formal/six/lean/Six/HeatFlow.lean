import Six.Operational
import Letters.FisherTangent

/-! Isotropic heat flow for a finite input. The reference variance grows
at the same rate as the noise variance. The calculation uses no
centering or power constraint, so it also applies within a class. -/

noncomputable section

namespace Six

open Letters Letters.Entropy Letters.ShiftLaw Real Set

namespace Heat

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (q : Law ι) (x : ι → E) {s t B p : ℝ}

/-- Doubled entropy above standard Gaussian noise. -/
def H (t : ℝ) : ℝ :=
  2 * scaledEntropy (√t) q x - (Module.finrank ℝ E : ℝ) * (1 + log (2 * π))

/-- The expected squared norm of the observation at variance t. -/
def moment (t : ℝ) : ℝ :=
  (∑ i, q.prob i * ‖x i‖ ^ 2) + (Module.finrank ℝ E : ℝ) * t

/-- Gaussian reference formula for doubled divergence at variance B. -/
def D (t B : ℝ) : ℝ :=
  (Module.finrank ℝ E : ℝ) * log B + moment q x t / B - Module.finrank ℝ E - H q x t

/-- Fisher information relative to a centered Gaussian of variance B,
with the mixed moment of the score and observation evaluated. -/
def J (t B : ℝ) : ℝ :=
  scaledFisher (√t) q x - 2 * Module.finrank ℝ E / B + moment q x t / B ^ 2

theorem H_derivative (ht : 0 < t) :
    HasDerivAt (H q x) (scaledFisher (√t) q x) t := by
  have h := (scaledEntropy_derivative q x ht).const_mul 2
  rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] at h
  exact h.sub_const _

theorem D_derivative (ht : 0 < t) (hB : 0 < p + t) :
    HasDerivAt (fun r => D q x r (p + r)) (-J q x t (p + t)) t := by
  have hd : HasDerivAt (moment q x) (Module.finrank ℝ E : ℝ) t := by
    have hu := (hasDerivAt_id' t).const_mul (Module.finrank ℝ E : ℝ)
    rw [mul_one] at hu
    exact hu.const_add _
  have hu : HasDerivAt (fun r => p + r) 1 t := (hasDerivAt_id' t).const_add p
  have he := ((((hu.log hB.ne').const_mul (Module.finrank ℝ E : ℝ)).add
    (hd.fun_div hu hB.ne')).sub_const (Module.finrank ℝ E : ℝ)).sub (H_derivative q x ht)
  convert he using 1
  · rfl
  unfold J
  field_simp
  ring

/-- Gross's inequality in the original units. -/
theorem D_le_mul_J (ht : 0 < t) (hB : 0 < B) :
    D q x t B ≤ B * J q x t B := by
  have h := fisher_tangent q x (sqrt_pos.mpr ht) hB
  rw [log_mul (show 2 * π * exp 1 ≠ 0 by positivity) hB.ne',
    log_mul (show 2 * π ≠ 0 by positivity) (exp_pos _).ne', log_exp] at h
  have he : B * J q x t B = B * scaledFisher (√t) q x -
      2 * Module.finrank ℝ E + moment q x t / B := by
    unfold J
    field_simp
  rw [he, D, H]
  linarith only [h]

/-- Contraction of the relative Fisher information after adding heat. -/
theorem J_contraction (ht : 0 < t) (hB : 0 < p + t) (hts : t ≤ s) :
    (p + s)^2 * J q x s (p + s) ≤ (p + t)^2 * J q x t (p + t) := by
  rcases hts.eq_or_lt with rfl | hts
  · exact le_rfl
  have hC : 0 < p + s := by linarith
  have hb := blachman q x (sqrt_pos.mpr ht) (sub_pos.mpr hts) hB
  rw [sq_sqrt ht.le, show t + (s - t) = s by ring,
    show p + t + (s - t) = p + s by ring] at hb
  field_simp at hb
  have he (r C : ℝ) (hC : 0 < C) :
      C^2 * J q x r C = C^2 * scaledFisher (√r) q x -
        2 * Module.finrank ℝ E * C + moment q x r := by
    unfold J
    field_simp
  rw [he _ _ hC, he _ _ hB]
  unfold moment
  linarith only [hb]

/-- Adding heat contracts doubled divergence by at least the ratio of
the original reference variance to its final value. -/
theorem contraction (ht : 0 < t) (hB : 0 < p + t) (hts : t ≤ s) :
    (p + s) * D q x s (p + s) ≤ (p + t) * D q x t (p + t) := by
  let f (r : ℝ) := (p + r) * D q x r (p + r)
  have df (r : ℝ) (hr : r ∈ Ici t) :
      HasDerivAt f (1 * D q x r (p + r) + (p + r) * -J q x r (p + r)) r := by
    have hu : HasDerivAt (fun v => p + v) 1 r := (hasDerivAt_id' r).const_add p
    have htr : t ≤ r := hr
    exact hu.fun_mul (D_derivative q x (ht.trans_le htr) (hB.trans_le (add_le_add_right htr p)))
  have ha : AntitoneOn f (Ici t) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _)
    · exact fun r hr => (df r hr).continuousAt.continuousWithinAt
    · exact fun r hr => (df r (interior_subset hr)).differentiableAt.differentiableWithinAt
    intro r hr
    have htr : t ≤ r := interior_subset hr
    rw [(df r htr).deriv, one_mul, mul_neg, ← sub_eq_add_neg]
    exact sub_nonpos.mpr (D_le_mul_J q x (ht.trans_le htr) (hB.trans_le (add_le_add_right htr p)))
  exact ha (mem_Ici.mpr le_rfl) (mem_Ici.mpr hts) hts

theorem D_nonneg (ht : 0 < t) (hB : 0 < B) : 0 ≤ D q x t B := by
  have h := scaledEntropy_cap q x (sqrt_pos.mpr ht) hB
  rw [sq_sqrt ht.le, log_mul (by positivity) hB.ne',
    log_mul (by positivity) (exp_pos 1).ne', log_exp] at h
  rw [D, H, moment, sub_nonneg]
  refine (sub_le_sub h le_rfl).trans_eq ?_
  field_simp
  ring

section Average

open Finset

variable {α : Type*} [Fintype α] (w : Law α) (r : α → Law ι) (y : α → ι → E)

theorem average_D_derivative (ht : 0 < t) (hB : 0 < p + t) :
    HasDerivAt (fun v => ∑ i, w.prob i * D (r i) (y i) v (p + v))
      (-(∑ i, w.prob i * J (r i) (y i) t (p + t))) t := by
  simp only [← sum_neg_distrib, ← mul_neg]
  exact HasDerivAt.fun_sum fun i _ => (D_derivative (r i) (y i) ht hB).const_mul _

theorem average_D_le_mul_J (ht : 0 < t) (hB : 0 < B) :
    (∑ i, w.prob i * D (r i) (y i) t B) ≤ B * ∑ i, w.prob i * J (r i) (y i) t B := by
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [mul_left_comm B]
  exact mul_le_mul_of_nonneg_left (D_le_mul_J _ _ ht hB) (w.nonneg i)

theorem average_contraction (ht : 0 < t) (hB : 0 < p + t) (hts : t ≤ s) :
    (p + s) * (∑ i, w.prob i * D (r i) (y i) s (p + s)) ≤
      (p + t) * (∑ i, w.prob i * D (r i) (y i) t (p + t)) := by
  rw [mul_sum, mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [mul_left_comm (p + s), mul_left_comm (p + t)]
  exact mul_le_mul_of_nonneg_left (contraction _ _ ht hB hts) (w.nonneg i)

/-- The same reference variance works in all classes. Optimizing it
after averaging gives a lower bound in terms of conditional entropy. -/
theorem average_fisher_lower (ht : 0 < t) (hn : 0 < (Module.finrank ℝ E : ℝ)) :
    (Module.finrank ℝ E : ℝ) *
      exp (-((∑ i, w.prob i * H (r i) (y i) t) / Module.finrank ℝ E)) ≤
        ∑ i, w.prob i * scaledFisher (√t) (r i) (y i) := by
  let m := (Module.finrank ℝ E : ℝ)
  let a := ∑ i, w.prob i * H (r i) (y i) t
  let C := exp (a / m)
  have hc : 0 < C := exp_pos _
  have aux (i : α) : a + m ≤ H (r i) (y i) t + C * scaledFisher (√t) (r i) (y i) := by
    have h := fisher_tangent (r i) (y i) (sqrt_pos.mpr ht) hc
    rw [log_mul (by positivity) hc.ne', log_mul (by positivity) (exp_pos 1).ne',
      log_exp, show log C = a / m by exact log_exp _] at h
    have hm : m * (a / m) = a := mul_div_cancel₀ _ hn.ne'
    unfold H
    unfold m at *
    linarith only [h, hm]
  have h := sum_le_sum (s := univ) fun i _ => mul_le_mul_of_nonneg_left (aux i) (w.nonneg i)
  rw [← sum_mul, w.total, one_mul] at h
  simp only [mul_add (w.prob _), mul_left_comm (w.prob _) C,
    sum_add_distrib, ← mul_sum] at h
  rw [exp_neg, ← div_eq_mul_inv, div_le_iff₀ hc, mul_comm _ C]
  exact (add_le_add_iff_left a).mp h

end Average

section Laws

open MeasureTheory ProbabilityTheory InformationTheory

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [MeasurableSingletonClass κ]
    (r : Law κ) (z : κ → E)

/-- Observation with independent Gaussian noise of variance t. -/
def law (t : ℝ) : Measure E :=
  (r.dist.prod (stdGaussian E)).map (fun w => z w.1 + √t • w.2)

private theorem kl_scale (ht : 0 < t) (hB : 0 < B) :
    klDiv (law r z t) (GaussianList.gaussian E B) =
      klDiv ((r.dist.prod (stdGaussian E)).map (fun w => units (√t) z w.1 + w.2))
        (GaussianList.gaussian E (B / t)) := by
  have hs := (sqrt_pos.mpr ht).ne'
  let e : E ≃ᵐ E :=
    ⟨⟨fun y => √t • y, fun y => (√t)⁻¹ • y,
      fun y => inv_smul_smul₀ hs y, fun y => smul_inv_smul₀ hs y⟩,
      measurable_id.const_smul _, measurable_id.const_smul _⟩
  have hg : (GaussianList.gaussian E (B / t)).map e = GaussianList.gaussian E B := by
    rw [GaussianList.gaussian_eq_map _ (div_pos hB ht), GaussianList.gaussian_eq_map _ hB,
      Measure.map_map e.measurable (show Measurable (fun y : E => √(B / t) • y) by fun_prop)]
    congr 1
    funext y
    change √t • (√(B / t) • y) = √B • y
    rw [smul_smul, sqrt_div hB.le, mul_div_cancel₀ _ hs]
  let : IsProbabilityMeasure (GaussianList.gaussian E (B / t)) :=
    GaussianList.gaussian_probability (div_pos hB ht)
  have hm : Measurable (fun w : κ × E => units (√t) z w.1 + w.2) :=
    ((measurable_of_finite (units (√t) z)).comp measurable_fst).add measurable_snd
  rw [Channel.kl_rearrange _ (GaussianList.gaussian E (B / t)) e, hg,
    Measure.map_map e.measurable hm, law]
  congr 2
  funext w
  change _ = √t • ((√t)⁻¹ • z w.1 + w.2)
  rw [smul_add, smul_inv_smul₀ hs]

/-- The reference expression is twice the KL divergence for the actual
observation, including when the centers have nonzero mean. -/
theorem D_kl (ht : 0 < t) (hB : 0 < B) :
    klDiv (law r z t) (GaussianList.gaussian E B) = ENNReal.ofReal (D r z t B / 2) := by
  let v := units (√t) z
  have hv := measurable_of_finite v
  have he : Smoothed.density r.dist v = Entropy.pdf r v := by
    funext y
    change _ = ∑ i, atom r v i y
    simp only [GaussianBlock.atom_eq, Smoothed.density, Law.integral_dist, smul_eq_mul]
  have hm : (∫ y, ‖y‖ ^ 2 ∂(r.dist.prod (stdGaussian E)).map (fun w => v w.1 + w.2)) =
      (Module.finrank ℝ E : ℝ) + (∑ i, r.prob i * ‖z i‖ ^ 2) / t := by
    rw [Smoothed.observation_law hv, he]
    change (∫ y, ‖y‖ ^ 2 ∂InformationDerivative.output r v) = _
    rw [InformationDerivative.integral_output, (mixture_moment r v).2, Finset.sum_div]
    refine congrArg ((Module.finrank ℝ E : ℝ) + ·) (Finset.sum_congr rfl fun i _ => ?_)
    rw [show v i = (√t)⁻¹ • z i from rfl, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      inv_pow, sq_sqrt ht.le]
    ring
  have hh : Smoothed.entropy r.dist v = entropy r v := by
    rw [Smoothed.entropy, he]
    rfl
  obtain ⟨hf, hk⟩ := OutputDivergence.divergence (μ := r.dist) hv Integrable.of_finite
    (div_pos hB ht)
  rw [kl_scale r z ht hB, ← ENNReal.ofReal_toReal hf, hk, hm, hh, D, H, moment,
    scaledEntropy_eq (sqrt_pos.mpr ht), log_sqrt ht.le, log_mul (by positivity) (div_pos hB ht).ne',
    log_div hB.ne' ht.ne']
  congr 1
  unfold v
  field_simp
  ring

theorem kl_contraction (ht : 0 < t) (hB : 0 < p + t) (hts : t ≤ s) :
    ENNReal.ofReal (p + s) * klDiv (law r z s) (GaussianList.gaussian E (p + s)) ≤
      ENNReal.ofReal (p + t) * klDiv (law r z t) (GaussianList.gaussian E (p + t)) := by
  have hC := hB.trans_le (add_le_add_right hts p)
  rw [D_kl r z (ht.trans_le hts) hC, D_kl r z ht hB, ← ENNReal.ofReal_mul hC.le,
    ← ENNReal.ofReal_mul hB.le, ← mul_div_assoc, ← mul_div_assoc]
  exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (contraction r z ht hB hts)
    zero_le_two)

end Laws

end Heat

namespace Word

variable {n : ℕ} (x : Word n) {p s t B : ℝ}

theorem D_eq_heat : x.D t B = Heat.D x.p x.X t B := by
  simp only [D, H, energy, Heat.D, Heat.H, Heat.moment, Channel.Space, finrank_euclideanSpace_fin]

theorem D_contraction (hp : 0 ≤ p) (ht : 0 < t) (hts : t ≤ s) :
    (p + s) * x.D s (p + s) ≤ (p + t) * x.D t (p + t) := by
  rw [x.D_eq_heat, x.D_eq_heat]
  exact Heat.contraction x.p x.X ht (add_pos_of_nonneg_of_pos hp ht) hts

end Word

end Six
