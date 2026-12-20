import Six.SyncWeighted
import Six.SyncRows

/-! The two blocks have different variance ratios. The coefficient on the
squared covariance within the first block stays close to one. -/

noncomputable section
namespace Six.SyncWeighted
open MeasureTheory Real Finset Six.SyncSeparation Six.SyncGradient Letters.Entropy
variable {κ : Type*} [Fintype κ] [DecidableEq κ]
    {σ S M R ε m : ℝ}

private theorem young (he : 0 < ε) (x y : ℝ) :
    x^2 ≤ (1+ε)*y^2 + (1+1/ε)*(x+y)^2 := by
  apply le_of_mul_le_mul_left _ he
  field_simp
  linarith only [sq_nonneg (x+(1+ε)*y)]

private theorem split_ratio (s C : κ → ℝ) (i : κ) (l u : Finset κ)
    (hi : i ∈ l) (hlu : Disjoint l u) (hall : l ∪ u = univ)
    (hσ : 0 < σ) (hs : ∀ j, σ ≤ s j) (hS : s i ≤ S) (hr : ∀ j ∈ l, s i / s j ≤ R) :
    (∑ j ∈ univ.erase i, s i / s j * C j ^ 2) ≤
      R*(∑ j ∈ l.erase i, C j ^ 2) + (S/σ)*(∑ j ∈ u, C j ^ 2) := by
  have hui : i ∉ u := disjoint_left.mp hlu hi
  have part : univ.erase i = l.erase i ∪ u := by
    rw [← hall]
    ext j
    by_cases h : j = i
    · simp [h, hui]
    · simp [h]
  rw [part, sum_union (hlu.mono_left (erase_subset i l)), mul_sum, mul_sum]
  refine add_le_add (sum_le_sum fun j hj =>
      mul_le_mul_of_nonneg_right (hr j (mem_of_mem_erase hj)) (sq_nonneg _))
    (sum_le_sum fun j _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
  rw [div_le_div_iff₀ (hσ.trans_le (hs j)) hσ]
  exact mul_le_mul hS (hs j) hσ.le ((hσ.trans_le (hs i)).le.trans hS)

theorem offdiag (s d C L : κ → ℝ) (i : κ) (l u : Finset κ) {a : ℝ}
    (hi : i ∈ l) (hlu : Disjoint l u) (hall : l ∪ u = univ)
    (hσ : 0 < σ) (he : 0 < ε)
    (hs : ∀ j, σ ≤ s j) (hS : s i ≤ S) (hr : ∀ j ∈ l, s i / s j ≤ R)
    (hd : ∀ j, d j ≤ 1+ε)
    (hrow : σ * (∑ j ∈ univ.erase i, (L j + √(s i/s j)*C j)^2) ≤ M*a) :
    (∑ j ∈ univ.erase i, d j * L j ^ 2) ≤
    (1+ε)^2*R * (∑ j ∈ l.erase i, C j ^ 2) +
      (1+ε)^2*(S/σ) * (∑ j ∈ u, C j ^ 2) + penalty σ M ε * a := by
  have hl (j : κ) : d j * L j ^ 2 ≤
      (1+ε)^2 * (s i/s j * C j^2) +
      (1+ε)*(1+1/ε) * (L j + √(s i/s j)*C j)^2 := by
    have hh := young he (L j) (√(s i/s j)*C j)
    rw [mul_pow, sq_sqrt (div_nonneg (hσ.trans_le (hs i)).le (hσ.trans_le (hs j)).le)] at hh
    refine (mul_le_mul_of_nonneg_right (hd j) (sq_nonneg _)).trans ?_
    exact (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 1+ε)).trans_eq (by ring)
  have he' : (∑ j ∈ univ.erase i, (L j + √(s i/s j)*C j)^2) ≤ M/σ*a := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hσ, mul_comm]
    exact hrow
  refine (sum_le_sum fun j _ => hl j).trans ?_
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  have h := mul_le_mul_of_nonneg_left (split_ratio s C i l u hi hlu hall hσ hs hS hr)
    (sq_nonneg (1+ε))
  have h' := mul_le_mul_of_nonneg_left he' (by positivity : 0 ≤ (1+ε)*(1+1/ε))
  exact (add_le_add h h').trans_eq (by unfold penalty; ring)

section Laws
variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (e : OrthonormalBasis κ ℝ E) (p : Law ι) (x : ι → E)
    (T ν : ℝ → κ → ℝ) (i : κ) (l u : Finset κ)

/-- Weighted covariance inequality for an actual finite input. This
applies to any row whose power does not exceed one. -/
theorem low_row (hx : ∑ a, p.prob a • x a = 0)
    (hi : i ∈ l) (hlu : Disjoint l u) (hall : l ∪ u = univ)
    (hσ : 0 < σ) (hσ1 : σ ≤ 1) (hM : 0 ≤ M) (hC : CovLe e p x univ M)
    (hc1 : C e p x i i ≤ 1) (he : 0 < ε) (he1 : ε < 1)
    (hm : 0 ≤ m) (hm2 : m ≤ 2)
    (hd : ∀ w ∈ J, ∀ j, HasDerivAt (fun v => T v j) (ν w j * T w j) w)
    (hs : ∀ w ∈ J, ∀ j, σ ≤ T w j) (hS : ∀ w ∈ J, ∀ j, T w j ≤ S)
    (hr : ∀ w ∈ J, ∀ j ∈ l, T w i / T w j ≤ R)
    (hn : ∀ w ∈ J, ∀ j, m ≤ ν w j)
    (hdj : ∀ w ∈ J, ∀ j, 2*m-ν w j ∈ Set.Icc (1-ε) (1+ε))
    (hiη : IntegrableOn (fun w => η e p x (T w) i) J)
    (hi' : IntegrableOn (deriv (fun w => e_sq e p x (T w) i)) J) :
    (1-ε)*C e p x i i*(1-C e p x i i) ≤
      (1+ε)^2*R * (∑ j ∈ l.erase i, C e p x i j ^ 2) +
      (1+ε)^2*(S/σ) * (∑ j ∈ u, C e p x i j ^ 2) +
      cost σ S M ε*(√(C e p x i i*(∫ w in J, η e p x (T w) i))+
        (∫ w in J, η e p x (T w) i)) := by
  have ht (w : ℝ) (hw : w ∈ J) (j : κ) := hσ.trans_le (hs w hw j)
  have hz : (0:ℝ) ∈ J := unit_subset (Set.left_mem_Icc.mpr zero_le_one)
  have hS0 := ((ht 0 hz i).trans_le (hS 0 hz i)).le
  have hc := C_nonneg e p x i
  refine weighted_integral hc (cost_nonneg hσ hS0 hM he)
    (fun w _ => η_nonneg e p x (T w) i) hiη
    (fun w hw => (gradient e p x i (hd w hw) (ht w hw)).differentiableAt) hi' ?_
  intro w hw
  have hJ := unit_subset hw
  have hrow := Λ_offdiag e p x (T w) i (hs w hJ) hσ hM hC hx
  have hsum := offdiag (T w) (fun j => 2*m-ν w j) (C e p x i)
    (fun j => Λ e p x (T w) i j) i l u hi hlu hall hσ he (hs w hJ) (hS w hJ i)
    (hr w hJ) (fun j => (hdj w hJ j).2) hrow
  have hh := hermite e p x i hx (hd w hJ) (ht w hJ) hm (hn w hJ)
  rw [← add_sum_erase _ _ (mem_univ i)] at hh
  refine weighted_point hw hσ hσ1 (hs w hJ i) (hS w hJ i) hM he he1 hc hc1
    (η_nonneg e p x (T w) i) hm2 (hdj w hJ i) (Λ_diag e p x (T w) i (ht w hJ i) hx)
    (e_sq_linear e p x (T w) i (ht w hJ i)) ?_
  linarith only [hh, hsum]

end Laws
end Six.SyncWeighted
