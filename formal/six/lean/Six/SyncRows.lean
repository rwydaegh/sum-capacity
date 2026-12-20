import Six.SyncHermite

/-! Row estimates for separately observed finite inputs. Test the residual
against a linear combination of coordinates before applying the covariance
bound. This keeps the estimate independent of the number of coordinates. -/

noncomputable section
namespace Six.SyncGradient
open Letters Letters.Entropy Finset MeasureTheory Real ProbabilityTheory
open scoped RealInnerProductSpace

variable {ι κ E : Type*} [Fintype ι] [Fintype κ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (e : OrthonormalBasis κ ℝ E) (p : Law ι) (x : ι → E)
    (S : κ → ℝ) (i j : κ)

/-- Upper bound on the covariance form restricted to a set of coordinates. -/
def CovLe (s : Finset κ) (M : ℝ) : Prop :=
  ∀ u : κ → ℝ, (∑ a, p.prob a * (∑ j ∈ s, u j * ⟪e j, x a⟫)^2) ≤ M * ∑ j ∈ s, (u j)^2

private theorem wcs (v w : ι → ℝ) :
    (∑ a, p.prob a * (v a * w a))^2 ≤
      (∑ a, p.prob a * v a ^ 2) * (∑ a, p.prob a * w a ^ 2) := by
  have hh := sum_mul_sq_le_sq_mul_sq univ (fun a => √(p.prob a) * v a)
    (fun a => √(p.prob a) * w a)
  have he (a : ι) : √(p.prob a) * v a * (√(p.prob a) * w a) = p.prob a * (v a * w a) := by
    rw [mul_mul_mul_comm, ← sq, sq_sqrt (p.nonneg a)]
  simpa only [he, mul_pow, sq_sqrt (p.nonneg _)] using hh

theorem cov_row {s : Finset κ} {M : ℝ} (hC : CovLe e p x s M) (hM : 0 ≤ M) (v : ι → ℝ) :
    (∑ j ∈ s, (∑ a, p.prob a * (v a * ⟪e j, x a⟫))^2) ≤
      M * ∑ a, p.prob a * v a^2 := by
  let u (j : κ) := ∑ a, p.prob a * (v a * ⟪e j, x a⟫)
  have he : (∑ a, p.prob a * (v a * ∑ j ∈ s, u j * ⟪e j, x a⟫)) = ∑ j ∈ s, u j^2 := by
    simp_rw [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [sq, show u j * u j = u j * ∑ a, p.prob a * (v a * ⟪e j, x a⟫) from rfl, mul_sum]
    exact sum_congr rfl fun a _ => by ring
  have h := (wcs p v (fun a => ∑ j ∈ s, u j * ⟪e j, x a⟫)).trans
    (mul_le_mul_of_nonneg_left (hC u) (sum_nonneg fun a _ => mul_nonneg (p.nonneg a) (sq_nonneg _)))
  rw [he, sq, ← mul_assoc, mul_comm _ M] at h
  change (∑ j ∈ s, u j ^ 2) ≤ _
  rcases (sum_nonneg (s := s) (fun j _ => sq_nonneg (u j))).eq_or_lt with hz | hp
  · rw [← hz]
    exact mul_nonneg hM (sum_nonneg fun a _ => mul_nonneg (p.nonneg a) (sq_nonneg _))
  exact le_of_mul_le_mul_right h hp

theorem C_nonneg : 0 ≤ C e p x i i :=
  sum_nonneg fun a _ => mul_nonneg (p.nonneg a) (mul_self_nonneg _)

/-- A row of the covariance squared is controlled by its own diagonal entry. -/
theorem C_row_sq {s : Finset κ} {M : ℝ} (hC : CovLe e p x s M) (hM : 0 ≤ M) :
    (∑ j ∈ s, C e p x i j ^ 2) ≤ M * C e p x i i := by
  simpa only [C, sq] using cov_row e p x hC hM (fun a => ⟪e i, x a⟫)

theorem trace_sq {s : Finset κ} {M : ℝ} (hC : CovLe e p x s M) (hM : 0 ≤ M) :
    (∑ i ∈ s, ∑ j ∈ s, C e p x i j ^ 2) ≤ M * ∑ i ∈ s, C e p x i i := by
  rw [mul_sum]
  exact sum_le_sum fun i _ => C_row_sq e p x i hC hM


private theorem low_one {c A B K ε ρ v u q : ℝ} (hc : 0 ≤ c) (hq : 0 ≤ q)
    (he : 0 < 1-ε) (hA : 1-ε ≤ A) (hg : A*ρ < 1-ε) (hv : v+c^2 ≤ ρ*c)
    (hrow : (1-ε)*c*(1-c) ≤ A*v + B*u + K*(√(c*q)+q)) :
    (1-ε-A*ρ)^2*c ≤ 2*(1-ε-A*ρ)*B*u + (2*(1-ε-A*ρ)*K+K^2)*q := by
  let δ := 1-ε-A*ρ
  have hd : 0 < δ := sub_pos.mpr hg
  have hlin : δ*c ≤ B*u + K*(√(c*q)+q) := by
    unfold δ
    linarith only [hrow, mul_le_mul_of_nonneg_left hv (he.le.trans hA),
      mul_le_mul_of_nonneg_right hA (sq_nonneg c)]
  have hs := sq_nonneg (δ*√c - K*√q)
  rw [sub_sq, mul_pow, mul_pow, sq_sqrt hc, sq_sqrt hq] at hs
  rw [sqrt_mul hc] at hlin
  change δ^2*c ≤ 2*δ*B*u + (2*δ*K+K^2)*q
  linarith only [hs, mul_le_mul_of_nonneg_left hlin hd.le]

/-- Aggregate the low rows. The covariance bound on the whole low principal
block controls all its off-diagonal entries, including those between the
two low subspaces. Only the squared cross block and integrated errors remain. -/
theorem low [DecidableEq κ] (l u : Finset κ) (ηbar : κ → ℝ) {ρ ε A B K : ℝ}
    (hC : CovLe e p x l ρ) (hρ : 0 ≤ ρ) (he : 0 < 1-ε) (hA : 1-ε ≤ A)
    (hg : A*ρ < 1-ε) (hη : ∀ i ∈ l, 0 ≤ ηbar i)
    (hrow : ∀ i ∈ l, (1-ε)*C e p x i i*(1-C e p x i i) ≤
      A*(∑ j ∈ l.erase i, C e p x i j ^ 2) + B*(∑ j ∈ u, C e p x i j ^ 2) +
      K*(√(C e p x i i*ηbar i)+ηbar i)) :
    (1-ε-A*ρ)^2 * (∑ i ∈ l, C e p x i i) ≤
      2*(1-ε-A*ρ)*B*(∑ i ∈ l, ∑ j ∈ u, C e p x i j ^ 2) +
      (2*(1-ε-A*ρ)*K+K^2)*(∑ i ∈ l, ηbar i) := by
  rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i hi => low_one (C_nonneg e p x i) (hη i hi) he hA hg ?_ (hrow i hi)
  rw [sum_erase_add _ _ hi]
  exact C_row_sq e p x i hC hρ

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local notation "γ" => stdGaussian E

private def avg (z : E) := ∑ b, p.prob b * R e p x S i b z

private def residual (a : ι) := ∫ z, R e p x S i a z - avg e p x S i z ∂γ

private theorem avg_lp : MemLp (avg e p x S i) 2 γ :=
  memLp_finsetSum univ fun b _ => (R_lp e p x S i b).const_smul (p.prob b)

omit [BorelSpace E] in
private theorem jensen {f : E → ℝ} (hf : MemLp f 2 γ) :
    (∫ z, f z ∂γ)^2 ≤ ∫ z, f z^2 ∂γ := by
  let m := ∫ z, f z ∂γ
  have hi := (hf.integrable (by simp)).mul_const (2*m)
  have he (z : E) : (f z - m)^2 = f z ^ 2 - f z * (2*m) + m^2 := by ring
  have h : 0 ≤ ∫ z, (f z - m)^2 ∂γ := integral_nonneg fun _ => sq_nonneg _
  simp_rw [he] at h
  rw [integral_add (hf.integrable_sq.sub' hi) (integrable_const _),
    integral_sub hf.integrable_sq hi, integral_mul_const, integral_const, probReal_univ, one_smul] at h
  unfold m at h
  linarith

omit [BorelSpace E] in
theorem η_nonneg : 0 ≤ η e p x S i :=
  sum_nonneg fun a _ => mul_nonneg (p.nonneg a) (integral_nonneg fun _ => sq_nonneg _)

private theorem residual_sq :
    (∑ a, p.prob a * (residual e p x S i a)^2) ≤ η e p x S i :=
  sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
    (jensen ((R_lp e p x S i a).sub (avg_lp e p x S i))) (p.nonneg a)

private theorem residual_pair (hx : ∑ a, p.prob a • x a = 0) :
    (∑ a, p.prob a * (residual e p x S i a * ⟪e j, x a⟫)) =
    ∑ a, p.prob a * ∫ z, R e p x S i a z * ⟪e j, x a⟫ ∂γ := by
  have h0 : (∑ a, p.prob a * ⟪e j, x a⟫) = 0 := by
    rw [show (∑ a, p.prob a * ⟪e j, x a⟫) = ⟪e j, ∑ a, p.prob a • x a⟫ by
      simp only [inner_sum, real_inner_smul_right], hx, inner_zero_right]
  have hr (a : ι) : residual e p x S i a =
      (∫ z, R e p x S i a z ∂γ) - ∫ z, avg e p x S i z ∂γ :=
    integral_sub ((R_lp e p x S i a).integrable (by simp)) ((avg_lp e p x S i).integrable (by simp))
  simp_rw [hr, sub_mul, mul_sub, integral_mul_const, sum_sub_distrib,
    mul_left_comm (p.prob _) (∫ z, avg e p x S i z ∂γ), ← mul_sum, h0, mul_zero, sub_zero]

/-- Diagonal part of the linear projection error. -/
theorem Λ_diag (hi : 0 < S i) (hx : ∑ a, p.prob a • x a = 0) :
    S i * (Λ e p x S i i - 1 + C e p x i i)^2 ≤ C e p x i i * η e p x S i := by
  classical
  have hh := wcs p (residual e p x S i) (fun a => ⟪e i, x a⟫)
  rw [residual_pair e p x S i i hx, R_pair e p x S i i hi hi, ite_eq_left rfl] at hh
  have he : √(S i) * (1 - C e p x i i) - √(S i) * Λ e p x S i i =
      -√(S i) * (Λ e p x S i i - 1 + C e p x i i) := by ring
  rw [he, mul_pow, neg_sq, sq_sqrt hi.le] at hh
  rw [mul_comm (C e p x i i)]
  apply hh.trans
  simpa only [C, sq] using mul_le_mul_of_nonneg_right (residual_sq e p x S i) (C_nonneg e p x i)

/-- The off-diagonal error of an entire row costs one covariance bound,
even when the coordinates of the finite input are dependent. -/
theorem Λ_offdiag [DecidableEq κ] {σ M : ℝ} (hs : ∀ j, σ ≤ S j) (hσ : 0 < σ)
    (hM : 0 ≤ M) (hC : CovLe e p x univ M) (hx : ∑ a, p.prob a • x a = 0) :
    σ * (∑ j ∈ univ.erase i, (Λ e p x S i j + √(S i / S j) * C e p x i j)^2) ≤
      M * η e p x S i := by
  have hpos (j : κ) : 0 < S j := hσ.trans_le (hs j)
  refine le_trans ?_ ((cov_row e p x hC hM (residual e p x S i)).trans
    (mul_le_mul_of_nonneg_left (residual_sq e p x S i) hM))
  rw [mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (erase_subset i univ)
    (fun _ _ _ => sq_nonneg _))
  refine sum_le_sum fun j hj => ?_
  have hne := (mem_erase.mp hj).1.symm
  rw [residual_pair e p x S i j hx, R_pair e p x S i j (hpos i) (hpos j), ite_eq_right hne]
  have he : √(S i) * (0-C e p x i j) - √(S j)*Λ e p x S i j =
      -√(S j)*(Λ e p x S i j + √(S i / S j)*C e p x i j) := by
    rw [sqrt_div (hpos i).le]
    have hn := (sqrt_pos.mpr (hpos j)).ne'
    field_simp
    ring
  rw [he, mul_pow, neg_sq, sq_sqrt (hpos j).le]
  exact mul_le_mul_of_nonneg_right (hs j) (sq_nonneg _)

open Letters.InformationDerivative FineDiagonal

variable {T ν : ℝ → κ → ℝ} {K : Set ℝ}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem residual_bound (a : ι) (z : E) :
    ‖R e p x S i a z - ⟪e i, z⟫‖ ≤
      ‖centers e x S‖ + ‖1+S i‖ * ‖centers e x S‖ := by
  let c := centers e x S
  have hm (y : E) : ‖mean p c y c‖ ≤ ‖c‖ := by
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ j, post p c y j * ‖c‖ := by
        refine sum_le_sum fun j _ => ?_
        rw [norm_smul, Real.norm_of_nonneg (post_nonneg _ _ _ _)]
        exact mul_le_mul_of_nonneg_left (norm_le_pi_norm c j) (post_nonneg _ _ _ _)
      _ = _ := by rw [← sum_mul, post_sum, one_mul]
  have hi (v : E) : ‖⟪e i,v⟫‖ ≤ ‖v‖ := by
    simpa only [e.orthonormal.1 i, one_mul] using norm_inner_le_norm (𝕜 := ℝ) (e i) v
  rw [R_mean, inner_add_right, add_sub_right_comm, add_sub_cancel_right]
  refine (norm_sub_le _ _).trans (add_le_add ((hi _).trans (norm_le_pi_norm c a)) ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left ((hi _).trans (hm _)) (norm_nonneg _)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem R_cont (hu : ContinuousOn (fun t => centers e x (T t)) K)
    (ht : ContinuousOn (fun t => T t i) K) (a : ι) (z : E) :
    ContinuousOn (fun t => R e p x (T t) i a z) K := by
  let U := fun t => centers e x (T t)
  have hU (j : ι) : ContinuousOn (fun t => U t j) K :=
    (continuous_apply j).comp_continuousOn hu
  have hA (j : ι) : ContinuousOn (fun t => atom p (U t) j (U t a + z)) K := by
    unfold atom Score.component
    fun_prop
  have hpdf : ContinuousOn (fun t => pdf p (U t) (U t a + z)) K :=
    continuousOn_finsetSum _ fun j _ => hA j
  have hpost (j : ι) : ContinuousOn (fun t => post p (U t) (U t a + z) j) K :=
    (hA j).div hpdf (fun _ _ => (pdf_pos _ _ _).ne')
  simp_rw [R_mean, mean]
  exact (continuousOn_const.inner ((hU a).add continuousOn_const)).sub
    ((continuousOn_const.add ht).mul (continuousOn_const.inner
      (continuousOn_finsetSum _ fun j _ => (hpost j).smul (hU j))))

/-- On a compact positive noise path the common unbounded Gaussian term
cancels from the residual before integration. -/
theorem integrableOn_η (hK : IsCompact K)
    (hd : ∀ w ∈ K, ∀ j, HasDerivAt (fun v => T v j) (ν w j * T w j) w)
    (hs : ∀ w ∈ K, ∀ j, 0 < T w j) :
    IntegrableOn (fun w => η e p x (T w) i) K := by
  have hu : ContinuousOn (fun t => centers e x (T t)) K := by
    intro w hw
    exact (HeatBlocks.centers_derivative e (hasDerivAt_const w x) (hd w hw)
      (hs w hw)).continuousAt.continuousWithinAt
  have ht : ContinuousOn (fun t => T t i) K :=
    fun w hw => (hd w hw i).continuousAt.continuousWithinAt
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn
    (hu.norm.add ((continuousOn_const.add ht : ContinuousOn (fun t => 1+T t i) K).norm.mul hu.norm))
  have hr (w : ℝ) (hw : w ∈ K) (a : ι) (z : E) : ‖R e p x (T w) i a z - ⟪e i,z⟫‖ ≤ B :=
    (residual_bound e p x (T w) i a z).trans ((le_abs_self _).trans (hB w hw))
  have ha (w : ℝ) (hw : w ∈ K) (z : E) : ‖avg e p x (T w) i z - ⟪e i,z⟫‖ ≤ B := by
    have eq : avg e p x (T w) i z - ⟪e i,z⟫ =
        ∑ a, p.prob a * (R e p x (T w) i a z - ⟪e i,z⟫) := by
      simp only [avg, mul_sub, sum_sub_distrib, ← sum_mul, p.total, one_mul]
    rw [eq]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ a, p.prob a * B := by
        refine sum_le_sum fun a _ => ?_
        rw [norm_mul, Real.norm_of_nonneg (p.nonneg _)]
        exact mul_le_mul_of_nonneg_left (hr w hw a z) (p.nonneg a)
      _ = _ := by rw [← sum_mul, p.total, one_mul]
  refine ContinuousOn.integrableOn_compact hK ?_
  refine continuousOn_finsetSum _ fun a _ => continuousOn_const.mul ?_
  refine continuousOn_of_dominated (F := fun w z =>
    (R e p x (T w) i a z - avg e p x (T w) i z)^2)
    (fun w _ => ((R_lp e p x (T w) i a).sub (avg_lp e p x (T w) i)).integrable_sq.aestronglyMeasurable)
    ?_ (integrable_const ((B+B)^2)) ?_
  · intro w hw
    filter_upwards with z
    rw [norm_pow]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    have hh := (norm_sub_le _ _).trans (add_le_add (hr w hw a z) (ha w hw z))
    simpa only [sub_sub_sub_cancel_right] using hh
  · filter_upwards with z
    exact ((R_cont e p x i hu ht a z).sub (continuousOn_finsetSum _ fun b _ =>
      continuousOn_const.mul (R_cont e p x i hu ht b z))).pow 2

end Six.SyncGradient
