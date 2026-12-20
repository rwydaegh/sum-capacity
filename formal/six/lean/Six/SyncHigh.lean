import Six.SyncWeightedRow
import Six.SyncLow

/-! High covariance rows. The higher block is diagonal. Its off-diagonal
error therefore depends only on the cross block and on the conditional
variance. Each row has an explicit common bound for its rate of decay. -/

noncomputable section
namespace Six.SyncWeighted
open MeasureTheory Real Finset Six.SyncSeparation Six.SyncGradient Letters.Entropy
variable {σ S M ε ρ c a b t B K : ℝ}

def loss (ρ ε B K : ℝ) : ℝ :=
  (2*((1-ε)*ρ)*(B+K)+K^2)/((1-ε)*ρ)^2

def diagonalCost (σ S M ε ρ : ℝ) : ℝ :=
  2*loss ρ ε ((1+ε)^2*(S/σ)) (cost σ S M ε) + 2*((1+S)^2+1)*(M/σ)

def highCost (σ S M ε ρ : ℝ) : ℝ :=
  2*diagonalCost σ S M ε ρ + (1+ε)^2*(S/σ) + penalty σ M ε + 4

theorem loss_nonneg (hρ : 0 < ρ) (he : ε < 1) (hB : 0 ≤ B) (hK : 0 ≤ K) :
    0 ≤ loss ρ ε B K := by
  have hh := sub_pos.mpr he
  unfold loss
  positivity

theorem diagonalCost_nonneg (hσ : 0 < σ) (hS : 0 ≤ S) (hM : 0 ≤ M) (hρ : 0 < ρ)
    (he : 0 < ε) (he1 : ε < 1) : 0 ≤ diagonalCost σ S M ε ρ := by
  unfold diagonalCost
  have hh := loss_nonneg hρ he1 (B := (1+ε)^2*(S/σ)) (by positivity)
    (cost_nonneg hσ hS hM he)
  positivity

theorem highCost_nonneg (hσ : 0 < σ) (hS : 0 ≤ S) (hM : 0 ≤ M) (hρ : 0 < ρ)
    (he : 0 < ε) (he1 : ε < 1) : 0 ≤ highCost σ S M ε ρ := by
  have hh := diagonalCost_nonneg hσ hS hM hρ he he1
  unfold highCost penalty
  positivity

/-- Absorb the square root after multiplication by the deficit from one.
No split according to the magnitude of the integrated error is needed. -/
theorem deficit_sq (hρ : 0 < ρ) (he : ε < 1) (hc : ρ ≤ c) (hc1 : c ≤ 1)
    (hb : 0 ≤ b) (ht : 0 ≤ t) (hB : 0 ≤ B) (hK : 0 ≤ K)
    (h : (1-ε)*c*(1-c) ≤ B*b+K*(√(c*t)+t)) :
    (1-c)^2 ≤ loss ρ ε B K * (b+t) := by
  have hp := sub_pos.mpr he
  have hc' := sub_nonneg.mpr hc1
  have hc0 := hρ.trans_le hc
  let d := (1-ε)*ρ
  have hd : 0 < d := mul_pos hp hρ
  have h₀ : d*(1-c) ≤ (B+K)*(b+t) + K*√(c*t) := by
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc hp.le) hc').trans
      (h.trans ?_)
    linarith only [mul_nonneg hK hb, mul_nonneg hB ht]
  have h₁ := mul_le_mul_of_nonneg_right h₀ (mul_nonneg hd.le hc')
  have h₂ := mul_le_of_le_one_left (show 0 ≤ d*((B+K)*(b+t)) by positivity)
    (show 1-c ≤ 1 by linarith only [hc0])
  have h₃ := sq_nonneg (d*(1-c)-K*√(c*t))
  rw [sub_sq, mul_pow K, sq_sqrt (mul_nonneg hc0.le ht)] at h₃
  change _ ≤ (2*d*(B+K)+K^2)/d^2 * (b+t)
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  have hs := mul_le_mul_of_nonneg_left
    ((mul_le_of_le_one_left ht hc1).trans (le_add_of_nonneg_left hb)) (sq_nonneg K)
  linarith only [h₁,h₂,h₃,hs]

private theorem diagonal_bound {s l u : ℝ}
    (hσ : 0 < σ) (hs : σ ≤ s) (hS : s ≤ S) (hM : 0 ≤ M)
    (hρ : 0 < ρ) (hc : ρ ≤ c) (hc' : c ≤ M) (he : 0 < ε) (he1 : ε < 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 ≤ t) (hu : 0 ≤ u)
    (henergy : u = 1-c+(1+s)*(l-1+c)) (hdiag : s*(l-1+c)^2 ≤ c*a)
    (hrow : c ≤ 1 → (1-ε)*c*(1-c) ≤
      (1+ε)^2*(S/σ)*b + cost σ S M ε * (√(c*t)+t)) :
    l^2 ≤ diagonalCost σ S M ε ρ*(b+t+a) := by
  have hs' := hσ.trans_le hs
  have hS' := hs'.trans_le hS
  have hK := cost_nonneg hσ hS'.le hM he
  have hB : 0 ≤ (1+ε)^2*(S/σ) := by positivity
  have hL := loss_nonneg hρ he1 hB hK
  have hl : (l-1+c)^2 ≤ M/σ*a := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hσ, mul_comm]
    exact (mul_le_mul_of_nonneg_right hs (sq_nonneg _)).trans
      (hdiag.trans (mul_le_mul_of_nonneg_right hc' ha))
  have hsq : (1-c)^2 ≤ loss ρ ε ((1+ε)^2*(S/σ)) (cost σ S M ε)*(b+t) +
      (1+S)^2*(M/σ*a) := by
    rcases le_total c 1 with h | h
    · exact (deficit_sq hρ he1 hc h hb ht hB hK (hrow h)).trans
        (le_add_of_nonneg_right (by positivity))
    have hh := pow_le_pow_left₀ (sub_nonneg.mpr h)
      (show c-1 ≤ (1+s)*(l-1+c) by linarith only [hu,henergy]) 2
    rw [mul_pow, ← neg_sub, neg_sq] at hh
    refine hh.trans ((mul_le_mul (pow_le_pow_left₀ (by positivity)
      (by linarith only [hS] : 1+s ≤ 1+S) 2) hl (sq_nonneg _) (by positivity)).trans ?_)
    exact le_add_of_nonneg_left (by positivity)
  unfold diagonalCost
  linarith only [hsq, hl, sq_nonneg ((l-1+c)-(1-c)),
    mul_nonneg hL ha, show 0 ≤ ((1+S)^2+1)*(M/σ)*(b+t) by positivity]

private theorem derivative_bound {l d m u u' : ℝ} (hσ : 0 < σ) (hS : 0 ≤ S) (hM : 0 ≤ M)
    (he : 0 < ε) (he1 : ε ≤ 1/10) (hm : m ≤ 2)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 ≤ t) (hu : 0 ≤ u)
    (hd : d ∈ Set.Icc (1-ε) (1+ε))
    (hdiag : l^2 ≤ diagonalCost σ S M ε ρ*(b+t+a))
    (hderiv : u' ≤ -d*u + d*l^2 + (1+ε)^2*(S/σ)*b + penalty σ M ε*a + 2*m*a) :
    u' ≤ -(9/10)*u + highCost σ S M ε ρ*(b+t+a) := by
  have hp : 0 ≤ penalty σ M ε := by unfold penalty; positivity
  have h₁ := mul_le_mul_of_nonneg_right (show 9/10 ≤ d by linarith only [hd.1,he1]) hu
  have h₂ := mul_le_mul_of_nonneg_right (show d ≤ 2 by linarith only [hd.2,he1]) (sq_nonneg l)
  have h₃ := mul_le_mul_of_nonneg_right hm ha
  have h₄ : 0 ≤ (1+ε)^2*(S/σ)*(t+a) := by positivity
  have h₅ : 0 ≤ (penalty σ M ε+4)*(b+t) := by positivity
  unfold highCost
  linarith only [hderiv,hdiag,h₁,h₂,h₃,h₄,h₅]

variable {κ ι E : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (e : OrthonormalBasis κ ℝ E) (p : Law ι) (x : ι → E)
    (T ν : ℝ → κ → ℝ) (i : κ) (l u : Finset κ)
    {m : ℝ}

/-- The diagonal term is controlled by the averaged estimate when the
variance is at most one, and by positivity of the energy otherwise.
A single differential inequality holds in both cases. -/
theorem high_row (hx : ∑ a, p.prob a • x a = 0)
    (hi : i ∈ u) (hlu : Disjoint l u) (hall : l ∪ u = univ)
    (hσ : 0 < σ) (hσ1 : σ ≤ 1) (hM : 0 ≤ M) (hC : CovLe e p x univ M)
    (hρ : 0 < ρ) (hc : ρ ≤ C e p x i i) (hdiag : ∀ j ∈ u, j ≠ i → C e p x i j = 0)
    (he : 0 < ε) (he1 : ε ≤ 1/10) (hm : 0 ≤ m) (hm2 : m ≤ 2)
    (hd : ∀ w ∈ J, ∀ j, HasDerivAt (fun v => T v j) (ν w j * T w j) w)
    (hs : ∀ w ∈ J, ∀ j, σ ≤ T w j) (hS : ∀ w ∈ J, ∀ j, T w j ≤ S)
    (hn : ∀ w ∈ J, ∀ j, m ≤ ν w j)
    (hdj : ∀ w ∈ J, ∀ j, 2*m-ν w j ∈ Set.Icc (1-ε) (1+ε))
    (hv : ∀ j, ContinuousOn (fun w => ν w j) J) (w : ℝ) (hw : w ∈ J) :
    deriv (fun v => e_sq e p x (T v) i) w ≤ -(9/10)*e_sq e p x (T w) i +
      highCost σ S M ε ρ*((∑ j ∈ l, C e p x i j ^ 2) +
        (∫ v in J, η e p x (T v) i) + η e p x (T w) i) := by
  have hp (v : ℝ) (h : v ∈ J) (j : κ) := hσ.trans_le (hs v h j)
  have hS0 := ((hp w hw i).trans_le (hS w hw i)).le
  have hr (v : ℝ) (h : v ∈ J) (j : κ) (_ : j ∈ u) : T v i / T v j ≤ S/σ := by
    rw [div_le_div_iff₀ (hp v h j) hσ]
    exact mul_le_mul (hS v h i) (hs v h j) hσ.le hS0
  have he' : ε < 1 := by linarith only [he1]
  have hall' : u ∪ l = univ := (union_comm _ _).trans hall
  have hz : (∑ j ∈ u.erase i, C e p x i j ^ 2) = 0 := by
    refine sum_eq_zero fun j hj => ?_
    rw [hdiag j (mem_of_mem_erase hj) (mem_erase.mp hj).1, zero_pow (by decide : (2:ℕ) ≠ 0)]
  have he0 : 0 ≤ e_sq e p x (T w) i :=
    sum_nonneg fun a _ => mul_nonneg (p.nonneg a) (integral_nonneg fun _ => sq_nonneg _)
  have ha := η_nonneg e p x (T w) i
  have hb : 0 ≤ ∑ j ∈ l, C e p x i j ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have ht : 0 ≤ ∫ v in J, η e p x (T v) i :=
    integral_nonneg fun _ => η_nonneg e p x _ i
  refine derivative_bound (l := Λ e p x (T w) i i) hσ hS0 hM he he1 hm2
    ha hb ht he0 (hdj w hw i) ?_ ?_
  · refine diagonal_bound hσ (hs w hw i) (hS w hw i) hM hρ hc
      (cov_diag_bound e p x hC hM (mem_univ i)) he he' ha hb ht he0
      (e_sq_linear e p x (T w) i (hp w hw i)) (Λ_diag e p x (T w) i (hp w hw i) hx) ?_
    intro hc1
    have hcJ : IsCompact J := isCompact_Icc
    have hh := low_row e p x T ν i u l hx hi hlu.symm hall' hσ hσ1 hM hC hc1 he he'
      hm hm2 hd hs hS hr hn hdj (integrableOn_η e p x i hcJ hd hp)
      (integrableOn_deriv e p x i hcJ hd hp hv)
    rwa [hz, mul_zero, zero_add] at hh
  · have hrow := Λ_offdiag e p x (T w) i (hs w hw) hσ hM hC hx
    have hsum := offdiag (T w) (fun j => 2*m-ν w j) (C e p x i)
      (fun j => Λ e p x (T w) i j) i u l hi hlu.symm hall' hσ he (hs w hw) (hS w hw i)
      (hr w hw) (fun j => (hdj w hw j).2) hrow
    rw [hz, mul_zero, zero_add] at hsum
    have hh := hermite e p x i hx (hd w hw) (hp w hw) hm (hn w hw)
    rw [← add_sum_erase _ _ (mem_univ i)] at hh
    linarith only [hh, hsum]

end Six.SyncWeighted
