import Six.SyncWeightedRow

/-! Synchronized low-coordinate power. The scale Q i changes a normalized
variance back to its physical units. It is also the factor on the squared
covariance between that coordinate and the unscaled high block. -/

noncomputable section
namespace Six.SyncGradient
open Letters.Entropy Finset Real MeasureTheory Six.SyncSeparation Six.SyncWeighted
open scoped RealInnerProductSpace

variable {ι κ E : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (e : OrthonormalBasis κ ℝ E) (p : Law ι) (x : ι → E)
    {l u : Finset κ} {ρ M : ℝ}

omit [DecidableEq κ] in
theorem cov_diag_bound (hC : CovLe e p x l ρ) (hρ : 0 ≤ ρ) {i : κ} (hi : i ∈ l) :
    C e p x i i ≤ ρ := by
  have h := (single_le_sum (f := fun j => C e p x i j ^ 2)
    (fun j _ => sq_nonneg _) hi).trans (C_row_sq e p x i hC hρ)
  by_contra! h'
  nlinarith

/-- An upper bound for both principal blocks implies a dimension-independent
bound for the full input, without independence between blocks. -/
theorem cov_union (hl : CovLe e p x l ρ) (hu : CovLe e p x u M)
    (hlu : Disjoint l u) : CovLe e p x (l ∪ u) (2 * max ρ M) := by
  intro v
  let f (s : Finset κ) (a : ι) := ∑ j ∈ s, v j * ⟪e j, x a⟫
  have hh (a : ι) : p.prob a * (f (l ∪ u) a)^2 ≤
      2 * (p.prob a * (f l a)^2 + p.prob a * (f u a)^2) := by
    have hr : f (l ∪ u) a = f l a + f u a := sum_union hlu
    rw [hr]
    linarith only [mul_nonneg (p.nonneg a) (sq_nonneg (f l a - f u a))]
  refine (sum_le_sum (s := univ) (fun a _ => hh a)).trans ?_
  rw [← mul_sum, sum_add_distrib, sum_union hlu, mul_assoc, mul_add (max ρ M)]
  exact mul_le_mul_of_nonneg_left (add_le_add
    ((hl v).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (sum_nonneg fun j _ => sq_nonneg _)))
    ((hu v).trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (sum_nonneg fun j _ => sq_nonneg _)))) (by norm_num)

omit [DecidableEq κ] in
private theorem scale_low (l u : Finset κ) (Q : κ → ℝ) {P δ B D H : ℝ}
    (hP : 0 ≤ P) (hQ : ∀ i ∈ l, 1 ≤ Q i ∧ Q i ≤ P) (hδ : 0 < δ) (hB : 0 ≤ B)
    (h : δ^2 * (∑ i ∈ l, C e p x i i) ≤
      2*δ*B*(∑ i ∈ l, ∑ j ∈ u, C e p x i j ^ 2) + D*H) :
    (∑ i ∈ l, Q i*C e p x i i) ≤ P/δ^2 *
      (2*δ*B*(∑ i ∈ l, Q i * (∑ j ∈ u, C e p x i j ^ 2)) + D*H) := by
  have hp : (∑ i ∈ l, Q i*C e p x i i) ≤ P * ∑ i ∈ l, C e p x i i := by
    rw [mul_sum]
    exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (hQ i hi).2 (C_nonneg e p x i)
  have hc : (∑ i ∈ l, ∑ j ∈ u, C e p x i j ^ 2) ≤
      ∑ i ∈ l, Q i * (∑ j ∈ u, C e p x i j ^ 2) :=
    sum_le_sum fun i hi => le_mul_of_one_le_left (sum_nonneg fun _ _ => sq_nonneg _) (hQ i hi).1
  refine hp.trans ?_
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_assoc, mul_comm _ (δ^2)]
  exact mul_le_mul_of_nonneg_left (h.trans
    (add_le_add (mul_le_mul_of_nonneg_left hc (by positivity)) le_rfl)) hP

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Physical low-block power in terms of squared cross covariance and
the integrated row errors. Q is the reference variance of each low
coordinate. The bound holds with either block empty. -/
theorem low_power (T ν : ℝ → κ → ℝ) (Q : κ → ℝ) {σ S r ε m P : ℝ}
    (hx : ∑ a, p.prob a • x a = 0) (hlu : Disjoint l u) (hall : l ∪ u = univ)
    (hl : CovLe e p x l ρ) (hu : CovLe e p x u M) (hρ : 0 ≤ ρ)
    (hP : 0 ≤ P) (hQ : ∀ i ∈ l, 1 ≤ Q i ∧ Q i ≤ P)
    (hσ : 0 < σ) (hσ1 : σ ≤ 1) (hS0 : 0 ≤ S) (hr1 : 1 ≤ r)
    (he : 0 < ε) (he1 : ε < 1) (hg : (1+ε)^2*r*ρ < 1-ε)
    (hm : 0 ≤ m) (hm2 : m ≤ 2)
    (hd : ∀ w ∈ J, ∀ j, HasDerivAt (fun v => T v j) (ν w j * T w j) w)
    (hs : ∀ w ∈ J, ∀ j, σ ≤ T w j) (hS : ∀ w ∈ J, ∀ j, T w j ≤ S)
    (hr : ∀ w ∈ J, ∀ i ∈ l, ∀ j ∈ l, T w i / T w j ≤ r)
    (hn : ∀ w ∈ J, ∀ j, m ≤ ν w j)
    (hdj : ∀ w ∈ J, ∀ j, 2*m-ν w j ∈ Set.Icc (1-ε) (1+ε))
    (hv : ∀ j, ContinuousOn (fun w => ν w j) J) :
    let δ := 1-ε-(1+ε)^2*r*ρ
    let B := (1+ε)^2*(S/σ)
    let K := SyncWeighted.cost σ S (2 * max ρ M) ε
    (∑ i ∈ l, Q i*C e p x i i) ≤ P/δ^2 *
      (2*δ*B*(∑ i ∈ l, Q i * (∑ j ∈ u, C e p x i j ^ 2)) +
        (2*δ*K+K^2)*(∑ i ∈ l, ∫ w in J, η e p x (T w) i)) := by
  intro δ B K
  have hA : 1-ε ≤ (1+ε)^2*r := by
    have hh := mul_le_mul_of_nonneg_left hr1 (sq_nonneg (1+ε))
    linarith only [hh, he, sq_nonneg ε]
  have hρ1 : ρ ≤ 1 := by
    by_contra! h
    have := mul_le_mul_of_nonneg_left h.le ((sub_pos.mpr he1).le.trans hA)
    linarith only [this, hg, hA]
  have hC := cov_union e p x hl hu hlu
  rw [hall] at hC
  have hM : 0 ≤ 2 * max ρ M := mul_nonneg (by norm_num) (hρ.trans (le_max_left _ _))
  have ht (w : ℝ) (hw : w ∈ J) (j : κ) : 0 < T w j := hσ.trans_le (hs w hw j)
  have hc : IsCompact J := isCompact_Icc
  refine scale_low e p x l u Q hP hQ (sub_pos.mpr hg) (by unfold B; positivity) ?_
  refine low e p x l u (fun i => ∫ w in J, η e p x (T w) i)
    hl hρ (sub_pos.mpr he1) hA hg (fun i _ => integral_nonneg fun w => η_nonneg e p x (T w) i) ?_
  intro i hi
  exact low_row e p x T ν i l u hx hi hlu hall hσ hσ1 hM hC
    ((cov_diag_bound e p x hl hρ hi).trans hρ1) he he1 hm hm2 hd hs hS
    (fun w hw => hr w hw i hi) hn hdj (integrableOn_η e p x i hc hd ht)
    (integrableOn_deriv e p x i hc hd ht hv)

end Six.SyncGradient
