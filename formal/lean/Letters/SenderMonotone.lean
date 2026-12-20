import Letters.SenderRegression
import Letters.Heated
import Letters.Subspace

/-! Directional Fisher information and estimation error under Gaussian
smoothing. We couple two observations by adding an independent Gaussian
increment to the first. An orthogonal rotation identifies the noise
unseen by the second observation. -/
noncomputable section

namespace Letters.Sender
open MeasureTheory ProbabilityTheory Channel Real
open scoped RealInnerProductSpace

variable {n : ℕ} {s t : ℝ} (u : Sender n)

section Moments

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {X Y Z : Ω → ℝ}

private theorem mul_integrable (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    Integrable (fun p => X p * Y p) μ := hX.integrable_mul hY

private theorem cross_linear (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) (hZ : MemLp Z 2 μ)
    (a b : ℝ) :
    (∫ p, (a * X p + b * Y p) * Z p ∂μ) =
      a * (∫ p, X p * Z p ∂μ) + b * (∫ p, Y p * Z p ∂μ) := by
  simp_rw [add_mul, mul_assoc]
  rw [integral_add ((mul_integrable hX hZ).const_mul a) ((mul_integrable hY hZ).const_mul b),
    integral_const_mul, integral_const_mul]

private theorem sq_linear (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ)
    (hxy : (∫ p, X p * Y p ∂μ) = 0) (a b : ℝ) :
    (∫ p, (a * X p + b * Y p) ^ 2 ∂μ) =
      a^2 * (∫ p, X p ^ 2 ∂μ) + b^2 * (∫ p, Y p ^ 2 ∂μ) := by
  have he (x y : ℝ) : (a*x + b*y)^2 = a^2*x^2 + (2*a*b)*(x*y) + b^2*y^2 := by ring
  simp_rw [he]
  have hi := hX.integrable_sq.const_mul (a^2)
  have hj := (mul_integrable hX hY).const_mul (2*a*b)
  rw [integral_add (hi.fun_add hj) (hY.integrable_sq.const_mul _), integral_add hi hj,
    integral_const_mul, integral_const_mul, integral_const_mul, hxy, mul_zero, add_zero]

private theorem projection_error (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ)
    (h : (∫ p, X p * Y p ∂μ) = ∫ p, Y p ^ 2 ∂μ) :
    (∫ p, (X p - Y p)^2 ∂μ) = (∫ p, X p ^ 2 ∂μ) - ∫ p, Y p ^ 2 ∂μ := by
  simp_rw [sub_sq, mul_assoc]
  have hi := (mul_integrable hX hY).const_mul 2
  rw [integral_add (hX.integrable_sq.sub' hi) hY.integrable_sq,
    integral_sub hX.integrable_sq hi, integral_const_mul, h]
  ring

private theorem projection_le (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ)
    (h : (∫ p, X p * Y p ∂μ) = ∫ p, Y p ^ 2 ∂μ) :
    (∫ p, Y p ^ 2 ∂μ) ≤ ∫ p, X p ^ 2 ∂μ := by
  rw [← sub_nonneg, ← projection_error hX hY h]
  exact integral_nonneg fun _ => sq_nonneg _

/-- Multiply the first score by the old variance and add the increment.
Its projection on the final score is the final variance times that score. -/
private theorem error_le {d : ℝ} (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ)
    (hZ : MemLp Z 2 μ) (hxy : (∫ p, X p * Y p ∂μ) = ∫ p, Y p ^ 2 ∂μ)
    (hxz : (∫ p, X p * Z p ∂μ) = 0)
    (hzy : (∫ p, Z p * Y p ∂μ) = (t-s) * ∫ p, Y p ^ 2 ∂μ)
    (hz : (∫ p, Z p ^ 2 ∂μ) = (t-s)*d) :
    s*d - s^2 * (∫ p, X p ^ 2 ∂μ) ≤ t*d - t^2 * (∫ p, Y p ^ 2 ∂μ) := by
  have hm : MemLp (fun p => s * X p + 1 * Z p) 2 μ :=
    (hX.const_mul s).add (hZ.const_mul 1)
  have he : (∫ p, (s * X p + 1 * Z p) * (t * Y p) ∂μ) = ∫ p, (t * Y p)^2 ∂μ := by
    simp_rw [mul_left_comm (s * X _ + 1 * Z _) t, mul_pow]
    rw [integral_const_mul, cross_linear hX hZ hY, hxy, hzy, integral_const_mul]
    ring
  have h := projection_le hm (hY.const_mul t) he
  change (∫ p, (t * Y p)^2 ∂μ) ≤ ∫ p, (s * X p + 1 * Z p)^2 ∂μ at h
  simp_rw [mul_pow t] at h
  rw [integral_const_mul, sq_linear hX hZ hxz, hz] at h
  linarith

end Moments

private theorem noise_sq (v : Space n) :
    (∫ z, ⟪v, z⟫ ^ 2 ∂stdGaussian (Space n)) = ‖v‖ ^ 2 := by
  have h := variance_dual_stdGaussian (innerSL ℝ v)
  rw [variance_eq_integral (innerSL ℝ v).continuous.aemeasurable,
    integral_strongDual_stdGaussian, innerSL_apply_norm] at h
  simpa only [sub_zero, innerSL_apply_apply] using h

private theorem noise_zero (v : Space n) :
    (∫ z, ⟪v, z⟫ ∂stdGaussian (Space n)) = 0 := by
  have hi : Integrable (fun z => z) (stdGaussian (Space n)) := IsGaussian.integrable_id
  rw [integral_inner hi, integral_id_stdGaussian, inner_zero_right]

private abbrev Sample := (u.W × u.I) × Space n
private abbrev Trial := Sample u × Space n
private abbrev extended := u.law.prod (stdGaussian (Space n))

private def noise (t : ℝ) (v : Space n) (p : Sample u) := (√t)⁻¹ * ⟪v, p.2⟫

private def dir (t : ℝ) (v : Space n) (p : Sample u) := ⟪v, u.f t p.1 p.2⟫

private def inc (c : ℝ) (v : Space n) (p : Trial u) := c * ⟪v, p.2⟫

private theorem noise_lp (t : ℝ) (v : Space n) : MemLp (noise u t v) 2 u.law := by
  have hi : MemLp (fun z => ⟪v, z⟫) 2 (stdGaussian (Space n)) :=
    IsGaussian.memLp_two_id.const_inner v
  exact (hi.const_mul _).comp_snd u.joint.dist

private theorem inc_lp (c : ℝ) (v : Space n) : MemLp (inc u c v) 2 (extended u) := by
  have hi : MemLp (fun z => ⟪v, z⟫) 2 (stdGaussian (Space n)) :=
    IsGaussian.memLp_two_id.const_inner v
  exact (hi.const_mul c).comp_snd u.law

private theorem noise_energy (ht : 0 < t) (v : Space n) :
    (∫ p, noise u t v p ^ 2 ∂u.law) = ‖v‖^2/t := by
  unfold noise law
  rw [integral_fun_snd (fun z => ((√t)⁻¹ * ⟪v, z⟫)^2), probReal_univ, one_smul]
  simp_rw [mul_pow]
  rw [integral_const_mul, noise_sq, inv_pow, sq_sqrt ht.le, div_eq_inv_mul]

private theorem inc_energy (hst : s ≤ t) (v : Space n) :
    (∫ p, inc u (√(t-s)) v p ^ 2 ∂extended u) = (t-s) * ‖v‖^2 := by
  unfold inc extended
  rw [integral_fun_snd (fun z => (√(t-s) * ⟪v, z⟫)^2), probReal_univ, one_smul]
  simp_rw [mul_pow]
  rw [integral_const_mul, noise_sq, sq_sqrt (sub_nonneg.mpr hst)]

private theorem inc_orthogonal (c : ℝ) (v : Space n) (F : Sample u → ℝ) :
    (∫ p, F p.1 * inc u c v p ∂extended u) = 0 := by
  unfold inc extended
  rw [integral_prod_mul F (fun z => c * ⟪v, z⟫), integral_const_mul, noise_zero, mul_zero,
    mul_zero]

/-- Adjoin a fresh Gaussian. After rotation the noise of the second
observation and its orthogonal complement are again independent. -/
private def turn (s t : ℝ) (p : Trial u) : Trial u :=
  let r := √s / √t
  let l := √(t-s) / √t
  ((p.1.1, r • p.1.2 + l • p.2), l • p.1.2 - r • p.2)

private theorem coeff_sq (hs : 0 < s) (hst : s ≤ t) :
    (√s / √t)^2 + (√(t-s) / √t)^2 = 1 := by
  rw [div_pow, div_pow, sq_sqrt hs.le, sq_sqrt (hs.le.trans hst),
    sq_sqrt (sub_nonneg.mpr hst), ← add_div, add_sub_cancel, div_self (hs.trans_le hst).ne']

private theorem turn_law (hs : 0 < s) (hst : s ≤ t) :
    MeasurePreserving (turn u s t) (extended u) (extended u) := by
  let γ := stdGaussian (Space n)
  let r := √s / √t
  let l := √(t-s) / √t
  let rot := fun p : Space n × Space n => (r • p.1 + l • p.2, l • p.1 - r • p.2)
  have hi : IndepFun Prod.fst Prod.snd (γ.prod γ) := indepFun_prod measurable_id measurable_id
  have hr : HasLaw rot (γ.prod γ) (γ.prod γ) :=
    Heated.rotation measurePreserving_fst.hasLaw measurePreserving_snd.hasLaw hi (coeff_sq hs hst)
  have hm : Measurable rot := by unfold rot; fun_prop
  have ha := measurePreserving_prodAssoc u.joint.dist γ γ
  exact (ha.symm MeasurableEquiv.prodAssoc).comp
    (((MeasurePreserving.id u.joint.dist).prod (hr.measurePreserving hm)).comp ha)

private theorem sum_noise (hs : 0 < s) (hst : s ≤ t) (p : Trial u) :
    √t • (turn u s t p).1.2 = √s • p.1.2 + √(t-s) • p.2 := by
  have ht := sqrt_pos.mpr (hs.trans_le hst)
  simp only [turn, smul_add, smul_smul, mul_div_cancel₀ _ ht.ne']

private theorem noise_inc (hs : 0 < s) (hst : s ≤ t) (v : Space n) (p : Trial u) :
    inc u (√(t-s)) v p =
      t * noise u t v (turn u s t p).1 + (-s) * noise u s v p.1 := by
  have h (x : ℝ) (hx : 0 < x) : x * (√x)⁻¹ = √x := by
    rw [← div_eq_mul_inv, div_eq_iff (sqrt_pos.mpr hx).ne', ← sq, sq_sqrt hx.le]
  have he := congrArg (fun z => ⟪v,z⟫) (sum_noise u hs hst p)
  simp only [real_inner_smul_right, inner_add_right] at he
  rw [inc, noise, noise, ← mul_assoc t, neg_mul, ← mul_assoc s, h _ hs, h _ (hs.trans_le hst)]
  linarith

private theorem noise_rotate (hs : 0 < s) (hst : s ≤ t) (v : Space n) (p : Trial u) :
    noise u s v p.1 = noise u t v (turn u s t p).1 +
      inc u ((√s)⁻¹ * (√(t-s) / √t)) v (turn u s t p) := by
  let r := √s / √t
  let l := √(t-s) / √t
  have hc : r^2 + l^2 = 1 := coeff_sq hs hst
  have he : (√t)⁻¹ = (√s)⁻¹ * r := by
    unfold r
    rw [div_eq_mul_inv, ← mul_assoc, inv_mul_cancel₀ (sqrt_pos.mpr hs).ne', one_mul]
  simp only [noise, turn, inc, inner_add_right, inner_sub_right, real_inner_smul_right]
  change (√s)⁻¹ * ⟪v,p.1.2⟫ = (√t)⁻¹ * (r * ⟪v,p.1.2⟫ + l * ⟪v,p.2⟫) +
    ((√s)⁻¹ * l) * (l * ⟪v,p.1.2⟫ - r * ⟪v,p.2⟫)
  rw [he]
  linear_combination -(√s)⁻¹ * ⟪v,p.1.2⟫ * hc

private theorem turn_integral (hs : 0 < s) (hst : s ≤ t) {G : Trial u → ℝ}
    (hi : Integrable G (extended u)) :
    (∫ p, G (turn u s t p) ∂extended u) = ∫ p, G p ∂extended u :=
  (turn_law u hs hst).hasLaw.integral_comp hi.aestronglyMeasurable

private theorem fst_integral (G : Sample u → ℝ) :
    (∫ p, G p.1 ∂extended u) = ∫ p, G p ∂u.law := by
  rw [extended, integral_fun_fst G, probReal_univ, one_smul]

private theorem rotated_integral (hs : 0 < s) (hst : s ≤ t) {G : Sample u → ℝ}
    (hi : Integrable G u.law) :
    (∫ p, G (turn u s t p).1 ∂extended u) = ∫ p, G p ∂u.law :=
  (turn_integral u hs hst (hi.comp_fst _)).trans (fst_integral u G)

private theorem noise_cross (hs : 0 < s) (hst : s ≤ t) (v : Space n)
    {G : Sample u → ℝ} (hG : MemLp G 2 u.law) :
    (∫ p, noise u s v p.1 * G (turn u s t p).1 ∂extended u) =
    ∫ p, noise u t v p * G p ∂u.law := by
  let c := (√s)⁻¹ * (√(t-s) / √t)
  have hi := (mul_integrable (noise_lp u t v) hG).comp_fst (stdGaussian (Space n))
  have hj := mul_integrable (hG.comp_fst (stdGaussian (Space n))) (inc_lp u c v)
  calc
    _ = ∫ p, noise u t v p.1 * G p.1 + G p.1 * inc u c v p ∂extended u := by
      refine Eq.trans ?_ (turn_integral u hs hst (hi.fun_add hj))
      apply integral_congr_ae
      filter_upwards with p
      rw [noise_rotate u hs hst v p, add_mul, mul_comm (inc u _ v _)]
    _ = _ := by
      rw [integral_add hi hj, inc_orthogonal, add_zero, fst_integral u (fun p => noise u t v p * G p)]

private theorem inc_cross (hs : 0 < s) (hst : s ≤ t) (v : Space n)
    {G : Sample u → ℝ} (hG : MemLp G 2 u.law) :
    (∫ p, inc u (√(t-s)) v p * G (turn u s t p).1 ∂extended u) =
      (t-s) * ∫ p, noise u t v p * G p ∂u.law := by
  have ht := turn_law u hs hst
  have hm : MemLp (fun p => noise u t v (turn u s t p).1) 2 (extended u) :=
    ht.hasLaw.memLp_comp ((noise_lp u t v).comp_fst _)
  have hn : MemLp (fun p => G (turn u s t p).1) 2 (extended u) :=
    ht.hasLaw.memLp_comp (hG.comp_fst _)
  simp_rw [noise_inc u hs hst v]
  rw [cross_linear hm ((noise_lp u s v).comp_fst _) hn, noise_cross u hs hst v hG,
    rotated_integral u hs hst (mul_integrable (noise_lp u t v) hG)]
  ring

private theorem next_obs (hs : 0 < s) (hst : s ≤ t) (p : Trial u) :
    u.obs t (turn u s t p).1.1 (turn u s t p).1.2 =
      ((u.obs s p.1.1 p.1.2).1, (u.obs s p.1.1 p.1.2).2 + √(t-s) • p.2) := by
  rw [obs, obs, sum_noise u hs hst, ← add_assoc]
  rfl

/-- A regression identity still holds against a test function of a
degraded observation. Freeze the extra noise and apply the original test. -/
private theorem fresh_test (hs : 0 < s) (hst : s ≤ t)
    {A B : Sample u → ℝ} (hA : MemLp A 2 u.law) (hB : MemLp B 2 u.law)
    (test : ∀ k : u.W × Space n → ℝ, Measurable k →
      MemLp (fun p => k (u.obs s p.1 p.2)) 2 u.law →
      (∫ p, A p * k (u.obs s p.1 p.2) ∂u.law) = ∫ p, B p * k (u.obs s p.1 p.2) ∂u.law)
    (hm : Measurable (fun p : Sample u => u.obs s p.1 p.2))
    {g : u.W × Space n → ℝ} (hg : Measurable g)
    (hG : MemLp (fun p => g (u.obs t p.1 p.2)) 2 u.law) :
    (∫ p, A p.1 * g (u.obs t (turn u s t p).1.1 (turn u s t p).1.2) ∂extended u) =
    ∫ p, B p.1 * g (u.obs t (turn u s t p).1.1 (turn u s t p).1.2) ∂extended u := by
  let k := fun z : Space n => fun y : u.W × Space n => g (y.1, y.2 + √(t-s) • z)
  have hk (z : Space n) : Measurable (k z) :=
    hg.comp (measurable_fst.prodMk (measurable_snd.add measurable_const))
  have hi : MemLp (fun p => g (u.obs t (turn u s t p).1.1 (turn u s t p).1.2))
      2 (extended u) := (turn_law u hs hst).hasLaw.memLp_comp (hG.comp_fst _)
  rw [integral_prod_symm _ (mul_integrable (hA.comp_fst _) hi),
    integral_prod_symm _ (mul_integrable (hB.comp_fst _) hi)]
  apply integral_congr_ae
  filter_upwards [hi.integrable_sq.prod_left_ae] with z hz
  simp_rw [next_obs u hs hst] at hz ⊢
  exact test (k z) (hk z) ((memLp_two_iff_integrable_sq
    ((hk z).comp hm).aestronglyMeasurable).mpr hz)

private theorem dir_lp (ht : 0 < t) (v : Space n) : MemLp (dir u t v) 2 u.law :=
  (u.memLp_f ht).const_inner v

private theorem score_meas (t : ℝ) (v : Space n) :
    Measurable (fun y => ⟪v, u.score t y⟫) :=
  (innerSL ℝ v).continuous.measurable.comp (u.measurable_score t)

private theorem diagonal (ht : 0 < t) (v : Space n) :
    (∫ p, noise u t v p * dir u t v p ∂u.law) = u.projected t v := by
  have he : (∫ p, dir u t v p * dir u t v p ∂u.law) =
      ∫ p, noise u t v p * dir u t v p ∂u.law :=
    u.projected_test ht v (score_meas u t v) (dir_lp u ht v)
  rw [← he]
  simp only [dir, projected, sq]

private theorem compare_scores (hs : 0 < s) (hst : s ≤ t) (v : Space n) :
    u.projected t v ≤ u.projected s v ∧
    s * ‖v‖^2 - s^2 * u.projected s v ≤ t * ‖v‖^2 - t^2 * u.projected t v := by
  have ht := hs.trans_le hst
  let P := fun p : Trial u => dir u s v p.1
  let Q := fun p : Trial u => dir u t v (turn u s t p).1
  let Z := inc u (√(t-s)) v
  have hP : MemLp P 2 (extended u) := (dir_lp u hs v).comp_fst _
  have hQ : MemLp Q 2 (extended u) :=
    (turn_law u hs hst).hasLaw.memLp_comp ((dir_lp u ht v).comp_fst _)
  have hZ := inc_lp u (√(t-s)) v
  have hp : (∫ p, P p ^ 2 ∂extended u) = u.projected s v :=
    fst_integral u (fun p => dir u s v p ^ 2)
  have hq : (∫ p, Q p ^ 2 ∂extended u) = u.projected t v :=
    rotated_integral u hs hst (dir_lp u ht v).integrable_sq
  have hpq : (∫ p, P p * Q p ∂extended u) = ∫ p, Q p ^ 2 ∂extended u := by
    rw [hq]
    exact (fresh_test u hs hst (dir_lp u hs v) (noise_lp u s v)
      (fun _ hk hi => u.projected_test hs v hk hi) (u.measurable_obs s)
      (score_meas u t v) (dir_lp u ht v)).trans
        ((noise_cross u hs hst v (dir_lp u ht v)).trans (diagonal u ht v))
  have hzq : (∫ p, Z p * Q p ∂extended u) = (t-s) * ∫ p, Q p ^ 2 ∂extended u := by
    rw [hq, ← diagonal u ht v]
    exact inc_cross u hs hst v (dir_lp u ht v)
  rw [← hp, ← hq]
  exact ⟨projection_le hP hQ hpq, error_le hP hQ hZ hpq
    (inc_orthogonal u _ v (dir u s v)) hzq (inc_energy u hst v)⟩

theorem projected_nonneg (t : ℝ) (v : Space n) : 0 ≤ u.projected t v :=
  integral_nonneg fun _ => sq_nonneg _

/-- The directional error in estimating the added noise equals that in
estimating the transmitted signal, since their sum is observed. -/
theorem mmse_eq (ht : 0 < t) (v : Space n) :
    (∫ p, ⟪v, √t • p.2 - t • u.f t p.1 p.2⟫ ^ 2 ∂u.law) =
      t * ‖v‖^2 - t^2 * u.projected t v := by
  have he (p : Sample u) : ⟪v, √t • p.2 - t • u.f t p.1 p.2⟫ =
      t * (noise u t v p - dir u t v p) := by
    have hc : t * (√t)⁻¹ = √t := by
      rw [← div_eq_mul_inv, div_eq_iff (sqrt_pos.mpr ht).ne', ← sq, sq_sqrt ht.le]
    rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right, noise, dir, mul_sub,
      ← mul_assoc, hc]
  simp_rw [he, mul_pow]
  rw [integral_const_mul, projection_error (noise_lp u t v) (dir_lp u ht v) (diagonal u ht v),
    noise_energy u ht]
  change t^2 * (‖v‖^2/t - u.projected t v) = _
  field_simp

/-- The conditional score in any direction has no more energy than
the corresponding scaled Gaussian noise. -/
theorem projected_le (ht : 0 < t) (v : Space n) : u.projected t v ≤ ‖v‖^2 / t :=
  (projection_le (noise_lp u t v) (dir_lp u ht v) (diagonal u ht v)).trans_eq
    (noise_energy u ht v)

/-- Gaussian smoothing decreases the directional Fisher information. -/
theorem projected_antitone (hs : 0 < s) (hst : s ≤ t) (v : Space n) :
    u.projected t v ≤ u.projected s v :=
  (compare_scores u hs hst v).1

/-- Gaussian smoothing increases the directional mean squared error. -/
theorem mmse_monotone (hs : 0 < s) (hst : s ≤ t) (v : Space n) :
    s * ‖v‖^2 - s^2 * u.projected s v ≤ t * ‖v‖^2 - t^2 * u.projected t v :=
  (compare_scores u hs hst v).2

theorem projected_unit {v : Space n} (hv : ‖v‖ = 1) :
    u.projected 1 v ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨u.projected_nonneg _ _, by simpa only [hv, one_pow, div_one] using u.projected_le one_pos v⟩

variable {ι : Type*} (e : ι → Space n) (he : ∀ i, ‖e i‖ = 1)

include he in
theorem monotoneAt (hs : 0 ≤ s) :
    Subspace.MonotoneAt s (fun i => u.projected 1 (e i))
      (fun i => u.projected (exp s) (e i)) := by
  intro i
  have ht := one_le_exp_iff.mpr hs
  refine ⟨u.projected_antitone one_pos ht (e i), ?_⟩
  have h := u.mmse_monotone one_pos ht (e i)
  rw [he i] at h
  linarith only [h]

include he in
theorem below (hs : 0 ≤ s) :
    Subspace.Below s (fun i => u.projected 1 (e i))
      (fun t i => u.projected (exp t) (e i)) := by
  intro i
  refine ⟨u.projected_nonneg _ _, ?_⟩
  have h := u.mmse_monotone (exp_pos (-s)) (exp_le_one_iff.mpr (neg_nonpos.mpr hs)) (e i)
  rw [he i] at h
  linarith only [h]

end Letters.Sender

