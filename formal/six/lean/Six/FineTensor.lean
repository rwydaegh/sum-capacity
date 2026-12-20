import Six.FineCorrelation

/-! A common maximal correlation bound for two independent channels
also bounds the channel formed by taking a linear combination of
their observations. The two input alphabets can have different sizes. -/

noncomputable section

namespace Six.Heat.Correlation

open Letters Letters.Entropy Letters.ShiftLaw MeasureTheory ProbabilityTheory Finset Real
open scoped RealInnerProductSpace

variable {ι κ E : Type*} [Fintype ι] [Fintype κ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local notation "γ" => stdGaussian E
local notation "γ₂" => Measure.prod (stdGaussian E) (stdGaussian E)

omit [BorelSpace E] in
private theorem integrate_left {f : E × E → E} (hf : MemLp f 2 γ₂) :
    MemLp (fun w => ∫ z, f (z, w) ∂γ) 2 γ ∧
      (∫ w, ‖∫ z, f (z, w) ∂γ‖ ^ 2 ∂γ) ≤ ∫ p, ‖f p‖ ^ 2 ∂γ₂ := by
  have hm : AEStronglyMeasurable (fun w => ∫ z, f (z, w) ∂γ) γ :=
    hf.aestronglyMeasurable.prod_swap.integral_prod_right'
  have hi := hf.norm.integrable_sq
  have he : ∀ᵐ w ∂γ, ‖∫ z, f (z, w) ∂γ‖ ^ 2 ≤ ∫ z, ‖f (z, w)‖ ^ 2 ∂γ := by
    filter_upwards [hi.prod_left_ae, (hf.integrable (by simp)).prod_left_ae] with w hw hw'
    let X := fun z => ‖f (z, w)‖
    have hx : MemLp X 2 γ :=
      (memLp_two_iff_integrable_sq hw'.norm.aestronglyMeasurable).mpr hw
    have hv := variance_nonneg X γ
    rw [variance_eq_sub hx] at hv
    exact (pow_le_pow_left₀ (norm_nonneg _) (norm_integral_le_integral_norm _) 2).trans
      (sub_nonneg.mp hv)
  have hj : Integrable (fun w => ‖∫ z, f (z, w) ∂γ‖ ^ 2) γ :=
    hi.integral_prod_right.mono' (hm.norm.pow 2) (he.mono fun w hw => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hw)
  refine ⟨(memLp_two_iff_integrable_sq_norm hm).mpr hj, ?_⟩
  rw [integral_prod_symm _ hi]
  exact integral_mono_ae hj hi.integral_prod_right he

variable (q : Law ι) (f : ι → E × E → E)

private def avg (z : E) := ∑ i, q.prob i • ∫ w, f i (z, w) ∂γ

omit [BorelSpace E] in
private theorem integrate_right {h : E × E → E} (hh : MemLp h 2 γ₂) :
    MemLp (fun z => ∫ w, h (z, w) ∂γ) 2 γ :=
  (integrate_left (hh.comp_measurePreserving Measure.measurePreserving_swap)).1

omit [BorelSpace E] in
private theorem avg_lp (hf : ∀ i, MemLp (f i) 2 γ₂) :
    MemLp (avg q f) 2 γ :=
  memLp_finsetSum univ fun i _ => (integrate_right (hf i)).const_smul (q.prob i)

omit [BorelSpace E] in
private theorem avg_integral (hf : ∀ i, MemLp (f i) 2 γ₂) :
    (∫ z, avg q f z ∂γ) = ∑ i, q.prob i • (∫ p, f i p ∂γ₂) := by
  unfold avg
  have hi (i : ι) : Integrable (fun z => q.prob i • ∫ w, f i (z, w) ∂γ) γ :=
    ((integrate_right (hf i)).integrable (by simp)).smul (q.prob i)
  rw [integral_finsetSum _ (fun i _ => hi i)]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_smul, integral_prod _ ((hf i).integrable (by simp))]

omit [BorelSpace E] in
private theorem avg_cross (hf : ∀ i, MemLp (f i) 2 γ₂) :
    (∑ i, q.prob i * ∫ p, ⟪avg q f p.1, f i p⟫ ∂γ₂) = ∫ z, ‖avg q f z‖ ^ 2 ∂γ := by
  have hi (i : ι) : Integrable (fun z => ⟪avg q f z, ∫ w, f i (z, w) ∂γ⟫) γ :=
    FineGaussian.pair_int (avg_lp q f hf) (integrate_right (hf i))
  have he (i : ι) :
      (∫ p, ⟪avg q f p.1, f i p⟫ ∂γ₂) = ∫ z, ⟪avg q f z, ∫ w, f i (z, w) ∂γ⟫ ∂γ := by
    rw [integral_prod _ (FineGaussian.pair_int ((avg_lp q f hf).comp_fst γ) (hf i))]
    apply integral_congr_ae
    filter_upwards [((hf i).integrable (by simp)).prod_right_ae] with z hz
    exact integral_inner hz _
  simp_rw [he, ← integral_const_mul]
  rw [← integral_finsetSum _ (fun i _ => (hi i).const_mul (q.prob i))]
  apply integral_congr_ae
  filter_upwards with z
  simp_rw [← real_inner_smul_right, ← inner_sum]
  exact real_inner_self_eq_norm_sq _

omit [BorelSpace E] in
private theorem avg_energy (hf : ∀ i, MemLp (f i) 2 γ₂) :
    (∑ i, q.prob i * ∫ p, ‖f i p - avg q f p.1‖ ^ 2 ∂γ₂) =
      (∑ i, q.prob i * ∫ p, ‖f i p‖ ^ 2 ∂γ₂) - ∫ z, ‖avg q f z‖ ^ 2 ∂γ := by
  have ha : MemLp (fun p => avg q f p.1) 2 γ₂ := (avg_lp q f hf).comp_fst γ
  have he (i : ι) : (∫ p, ‖f i p - avg q f p.1‖ ^ 2 ∂γ₂) =
      (∫ p, ‖f i p‖ ^ 2 ∂γ₂) - 2 * (∫ p, ⟪avg q f p.1, f i p⟫ ∂γ₂) +
        ∫ z, ‖avg q f z‖ ^ 2 ∂γ := by
    have hi := (hf i).norm.integrable_sq
    have hj := (FineGaussian.pair_int ha (hf i)).const_mul 2
    have hk := ha.norm.integrable_sq
    simp_rw [norm_sub_sq_real, real_inner_comm (avg q f _)]
    have hij : Integrable (fun p => ‖f i p‖ ^ 2 - 2 * ⟪avg q f p.1, f i p⟫) γ₂ := hi.sub hj
    rw [integral_add hij hk, integral_sub hi hj, integral_const_mul,
      integral_fun_fst (fun x => ‖avg q f x‖ ^ 2), probReal_univ, one_smul]
  simp_rw [he, mul_add, mul_sub, mul_left_comm (q.prob _) 2, sum_add_distrib,
    sum_sub_distrib, ← mul_sum, ← sum_mul, avg_cross q f hf, q.total, one_mul]
  ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem discrete_energy (v : ι → E) (m : E) (hm : ∑ i, q.prob i • v i = m) :
    (∑ i, q.prob i * ‖v i - m‖ ^ 2) = (∑ i, q.prob i * ‖v i‖ ^ 2) - ‖m‖ ^ 2 := by
  have he : ∑ i, q.prob i * ⟪m, v i⟫ = ‖m‖ ^ 2 := by
    simp_rw [← real_inner_smul_right, ← inner_sum, hm, real_inner_self_eq_norm_sq]
  simp_rw [norm_sub_sq_real, real_inner_comm m _, mul_add, mul_sub,
    mul_left_comm (q.prob _) 2, sum_add_distrib, sum_sub_distrib,
    ← mul_sum, ← sum_mul, he, q.total, one_mul]
  ring

variable {δ : ℝ} {y : ι → E}

omit [BorelSpace E] in
/-- Average the centered test over the noise of the first channel
and apply the second correlation bound to the resulting function. -/
private theorem row (hδ : 0 ≤ δ) (hy : Correlation q y δ) (F : E → E → E)
    (hf : ∀ i, MemLp (f i) 2 γ₂) (he : ∀ i z w, f i (z, w) = F z (y i + w)) :
    (∑ i, q.prob i * ‖∫ p, f i p ∂γ₂‖ ^ 2) - ‖∫ z, avg q f z ∂γ‖ ^ 2 ≤
      δ * ((∑ i, q.prob i * ∫ p, ‖f i p‖ ^ 2 ∂γ₂) - ∫ z, ‖avg q f z‖ ^ 2 ∂γ) := by
  let G (w : E) := ∫ z, F z w - avg q f z ∂γ
  let V (i : ι) (p : E × E) := f i p - avg q f p.1
  have hA := avg_lp q f hf
  have hV (i : ι) : MemLp (V i) 2 γ₂ := (hf i).sub (hA.comp_fst γ)
  have heq (i : ι) (w : E) : G (y i + w) = ∫ z, V i (z,w) ∂γ := by
    simp only [G, V, he]
  have hG (i : ι) : MemLp (fun w => G (y i + w)) 2 γ := by
    simp_rw [heq]
    exact (integrate_left (hV i)).1
  have hmean (i : ι) :
      (∫ w, G (y i + w) ∂γ) = (∫ p, f i p ∂γ₂) - ∫ z, avg q f z ∂γ := by
    simp_rw [heq]
    rw [← integral_prod_symm _ ((hV i).integrable (by simp))]
    unfold V
    have hi : Integrable (fun p : E × E => avg q f p.1) γ₂ :=
      (hA.comp_fst γ).integrable (by simp)
    rw [integral_sub ((hf i).integrable (by simp)) hi,
      integral_fun_fst (avg q f), probReal_univ, one_smul]
  have hzero : (∑ i, q.prob i • ∫ w, G (y i + w) ∂γ) = 0 := by
    simp_rw [hmean, smul_sub, sum_sub_distrib, ← sum_smul, q.total, one_smul,
      avg_integral q f hf, sub_self]
  have hc := hy G hG hzero
  simp_rw [hmean] at hc
  rw [discrete_energy q _ _ (avg_integral q f hf).symm] at hc
  rw [← avg_energy q f hf]
  refine hc.trans (mul_le_mul_of_nonneg_left (sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left ?_ (q.nonneg i)) hδ)
  simp_rw [heq]
  exact (integrate_left (hV i)).2

variable {p : Law κ} {x : κ → E}

omit [BorelSpace E] in
private theorem tensor_bound (hδ : 0 ≤ δ) (hx : Correlation p x δ) (hy : Correlation q y δ)
    (F : E → E → E) (V : κ → ι → E × E → E)
    (hf : ∀ i j, MemLp (V i j) 2 γ₂)
    (he : ∀ i j z w, V i j (z, w) = F (x i + z) (y j + w))
    (h0 : (∑ i, p.prob i • ∑ j, q.prob j • ∫ v, V i j v ∂γ₂) = 0) :
    (∑ i, p.prob i * ∑ j, q.prob j * ‖∫ v, V i j v ∂γ₂‖ ^ 2) ≤
      δ * ∑ i, p.prob i * ∑ j, q.prob j * ∫ v, ‖V i j v‖ ^ 2 ∂γ₂ := by
  let G (u : E) := ∑ j, q.prob j • ∫ w, F u (y j + w) ∂γ
  have heq (i : κ) (z : E) : G (x i + z) = avg q (V i) z := by
    simp only [G, avg, he]
  have hG (i : κ) : MemLp (fun z => G (x i + z)) 2 γ := by
    simp_rw [heq]
    exact avg_lp q (V i) (hf i)
  have hzero : (∑ i, p.prob i • ∫ z, G (x i + z) ∂γ) = 0 := by
    simp_rw [heq, avg_integral q (V _) (hf _)]
    exact h0
  have h₁ := hx G hG hzero
  simp_rw [heq] at h₁
  have h₂ := sum_le_sum (s := univ) fun i _ =>
    mul_le_mul_of_nonneg_left (row q (V i) hδ hy (fun z => F (x i + z)) (hf i) (he i))
      (p.nonneg i)
  simp_rw [mul_left_comm (p.prob _) δ, ← mul_sum, mul_sub (p.prob _), sum_sub_distrib] at h₂
  linarith only [h₁, h₂]

/-- Linear processing of two independent observations preserves the
larger of their squared correlation bounds. -/
theorem combine {q : Law ι} (hδ : 0 ≤ δ) (hx : Correlation p x δ) (hy : Correlation q y δ)
    {a b : ℝ} (hab : a^2 + b^2 = 1) :
    Correlation (mix p q) (fun ij => a • x ij.1 + b • y ij.2) δ := by
  intro g hg h0
  let R (v : E × E) := a • v.1 + b • v.2
  have hr : HasLaw R γ γ₂ :=
    measurePreserving_fst.hasLaw.fun_comp (Heated.rotation measurePreserving_fst.hasLaw
      measurePreserving_snd.hasLaw (indepFun_prod measurable_id measurable_id) hab)
  let V (i : κ) (j : ι) (v : E × E) := g (a • x i + b • y j + R v)
  have hV (i : κ) (j : ι) : MemLp (V i j) 2 γ₂ := hr.memLp_comp (hg (i,j))
  have he (i : κ) (j : ι) : (∫ v, V i j v ∂γ₂) = ∫ z, g (a • x i + b • y j + z) ∂γ :=
    hr.integral_comp (hg (i,j)).aestronglyMeasurable
  have hu (i : κ) (j : ι) :
      (∫ v, ‖V i j v‖ ^ 2 ∂γ₂) = ∫ z, ‖g (a • x i + b • y j + z)‖ ^ 2 ∂γ :=
    hr.integral_comp (hg (i,j)).norm.integrable_sq.aestronglyMeasurable
  have hz : (∑ i, p.prob i • ∑ j, q.prob j • ∫ v, V i j v ∂γ₂) = 0 := by
    simpa only [mix, Fintype.sum_prod_type, smul_sum, he, mul_smul] using h0
  have hm (i : κ) (j : ι) (z w : E) : V i j (z,w) = g (a • (x i + z) + b • (y j + w)) := by
    simp only [V, R, smul_add, add_add_add_comm (a • x i) (b • y j)]
  have h := tensor_bound q hδ hx hy (fun u v => g (a • u + b • v)) V hV hm hz
  simpa only [mix, Fintype.sum_prod_type, mul_sum, mul_assoc, he, hu] using h

/-- Two readings at variance r with coefficients 1 and a combine to
give the reading of the joined word at variance (1+a²)r. -/
theorem join {n : ℕ} (u v : Word n) (a : ℝ) {r : ℝ} (hr : 0 < r) (hδ : 0 ≤ δ)
    (hu : Correlation u.p (units (√r) u.X) δ)
    (hv : Correlation v.p (units (√r) v.X) δ) :
    Correlation (u.join v a).p (units (√((1 + a^2)*r)) (u.join v a).X) δ := by
  let b := √(1 + a^2)
  have hb : 0 < b := by unfold b; positivity
  have hsq : b ^ 2 = 1 + a^2 := sq_sqrt (by positivity)
  have hab : b⁻¹ ^ 2 + (a/b) ^ 2 = 1 := by
    rw [inv_pow, div_pow]
    field_simp
    linarith
  have h := combine hδ hu hv hab
  have he : units (√((1 + a^2)*r)) (u.join v a).X =
      fun ij : u.I × v.I => b⁻¹ • units (√r) u.X ij.1 + (a/b) • units (√r) v.X ij.2 := by
    funext ij
    simp only [units, Word.join, sqrt_mul' _ hr.le,
      smul_add, smul_smul, mul_inv, b, div_eq_mul_inv]
    congr 2
    ring
  rw [he]
  exact h

end Six.Heat.Correlation
