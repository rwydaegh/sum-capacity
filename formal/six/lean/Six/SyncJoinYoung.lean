import Six.SyncJoinRate

/-! Dimension-free constants in the separation of the two posterior
regressions. Only the low coordinates have a clock discrepancy. -/

noncomputable section
namespace Six.SyncJoin
open MeasureTheory ProbabilityTheory Letters Letters.Channel Real Sync SyncGradient
  Finset
open scoped RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

omit [InnerProductSpace ℝ E] in
theorem triple_norm (x y z : E) :
    ‖x+y+z‖^2 ≤ 3*(‖x‖^2+‖y‖^2+‖z‖^2) := by
  have hh := (norm_add_le (x+y) z).trans (add_le_add (norm_add_le x y) le_rfl)
  nlinarith only [pow_le_pow_left₀ (norm_nonneg _) hh 2,
    sq_nonneg (‖x‖-‖y‖),sq_nonneg (‖x‖-‖z‖),sq_nonneg (‖y‖-‖z‖)]

theorem separate_row (u x z : E) {h s r : ℝ} (hh : h ∈ Set.Icc (0:ℝ) 1)
    (hs : s ∈ Set.Icc (1/4:ℝ) 5) (hr : 1/100 ≤ r) :
    ‖u‖^2 ≤ 300 * (r*‖u - (1+h) • x - (1+s) • z‖^2) + 108*(‖x‖^2+‖z‖^2) := by
  let v := u - (1+h) • x - (1+s) • z
  have he : v + (1+s) • z + (1+h) • x = u := by unfold v; abel
  have hu := triple_norm v ((1+s) • z) ((1+h) • x)
  rw [he,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,mul_pow,mul_pow,sq_abs,sq_abs] at hu
  have hx : (1+h)^2 ≤ 36 := by nlinarith only [hh.1,hh.2]
  have hz : (1+s)^2 ≤ 36 := by nlinarith only [hs.1,hs.2]
  change _ ≤ 300 * (r*‖v‖^2) + _
  linarith only [hu,mul_le_mul_of_nonneg_right hr (sq_nonneg ‖v‖),
    mul_le_mul_of_nonneg_right hx (sq_nonneg ‖x‖),mul_le_mul_of_nonneg_right hz (sq_nonneg ‖z‖)]

theorem signed_row {d e g : ℝ} (hd : 0 ≤ d) (he : 0 ≤ e)
    (hg : g^2 ≤ 4*d*e) : |g| ≤ d/2 + 2*e := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs]
  nlinarith only [hg,sq_nonneg (d/2-2*e)]

theorem drift_row {d e g a σ : ℝ} (hd : 0 ≤ d) (he : 0 ≤ e)
    (hg : g^2 ≤ 4*d*e) (ha : |a| ≤ σ) :
    a*g ≤ d/200 + 200*σ^2*e := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow]
  have hh : a^2 ≤ σ^2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) ha 2
  have h₁ := mul_le_mul hh hg (sq_nonneg g) (sq_nonneg σ)
  nlinarith only [h₁,sq_nonneg (d/200 - 200*σ^2*e)]

/-- The factor 6 is an upper bound on the width in log time. -/
theorem separate_cost {d e Γ L D σ : ℝ}
    (hd : 0 ≤ d) (he : 0 ≤ e) (hΓ : 0 ≤ Γ) (hl : Γ ≤ 25*L)
    (hr : D ≤ 2*Γ + d/200 + 200*σ^2*e - d/100) :
    300*L + 108*d ≤ 26000000*(L + σ^2*e/6) - 21600*D ∧
    2*d + Γ + 2*e ≤ 26000000*(L + σ^2*e/6) - 21600*D + 2*e := by
  constructor <;> linarith only [hd,hΓ,hl,hr,mul_nonneg (sq_nonneg σ) he]

variable {κ : Type} [Fintype κ] [DecidableEq κ]
  {l u : Finset κ} (g dx dz e a ν : κ → ℝ) {D Γ A σ : ℝ}

def excess (dx dz : κ → ℝ) := ∑ i, (dx i+dz i)

theorem discrepancy (hl : Disjoint l u) (hall : l ∪ u = univ)
    (hx : ∀ i, 0 ≤ dx i) (hz : ∀ i, 0 ≤ dz i) (he : ∀ i, 0 ≤ e i)
    (ha : ∀ i, 1/100 ≤ a i) (hv : ∀ i, 1/100 ≤ ν i)
    (hg : ∀ i ∈ l, (g i)^2 ≤ 4*dx i*e i)
    (hm : ∀ i ∈ l, |a i+ν i-A| ≤ σ) (hu : ∀ i ∈ u, a i+ν i = A)
    (hA : A ≤ 2) (hΓ : 0 ≤ Γ) (hG : ∑ i, g i = Γ)
    (hD : D = ∑ i, ((a i+ν i)*g i - a i*dx i - ν i*dz i)) :
    D ≤ 2*Γ + excess dx dz/200 + 200*σ^2*(∑ i ∈ l, e i) - excess dx dz/100 := by
  have hd : (∑ i, (a i+ν i-A)*g i) ≤ (∑ i, dx i)/200 + 200*σ^2*(∑ i ∈ l, e i) := by
    have hu' : (∑ i ∈ u, (a i+ν i-A)*g i) = 0 :=
      sum_eq_zero fun i hi => by rw [hu i hi,sub_self,zero_mul]
    conv_lhs => rw [← hall, sum_union hl,hu',add_zero]
    have hxl : (∑ i ∈ l, dx i) ≤ ∑ i, dx i :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => hx i
    refine le_trans ?_ (add_le_add (div_le_div_of_nonneg_right hxl (by norm_num : (0:ℝ) ≤ 200)) le_rfl)
    rw [Finset.sum_div,mul_sum,← sum_add_distrib]
    exact sum_le_sum fun i hi => drift_row (hx i) (he i) (hg i hi) (hm i hi)
  have heq : D = A*Γ + (∑ i, (a i+ν i-A)*g i) - (∑ i, (a i*dx i + ν i*dz i)) := by
    rw [hD,← hG,mul_sum,← sum_add_distrib,← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by ring
  have hpay : excess dx dz/100 ≤ ∑ i, (a i*dx i+ν i*dz i) := by
    rw [excess,Finset.sum_div]
    refine sum_le_sum fun i _ => ?_
    linarith only [mul_le_mul_of_nonneg_right (ha i) (hx i),mul_le_mul_of_nonneg_right (hv i) (hz i)]
  have htot : (∑ i, dx i) ≤ excess dx dz :=
    sum_le_sum fun i _ => le_add_of_nonneg_right (hz i)
  linarith only [hd,heq,hpay,htot,mul_le_mul_of_nonneg_right hA hΓ]

theorem signed_difference (hl : Disjoint l u) (hall : l ∪ u = univ)
    (hx : ∀ i, 0 ≤ dx i) (hz : ∀ i, 0 ≤ dz i) (he : ∀ i, 0 ≤ e i)
    (hg : ∀ i ∈ l, (g i)^2 ≤ 4*dx i*e i) (hΓ : 0 ≤ Γ) (hG : ∑ i, g i = Γ) :
    |(∑ i ∈ u, dx i) - (∑ i ∈ u, g i)| ≤ 2*excess dx dz + Γ + 2*(∑ i ∈ l,e i) := by
  have ht (s : Finset κ) : (∑ i ∈ s, dx i) ≤ excess dx dz :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => hx i)).trans
      (sum_le_sum fun i _ => le_add_of_nonneg_right (hz i))
  have hs : |∑ i ∈ l,g i| ≤ (∑ i ∈ l,dx i)/2 + 2*(∑ i ∈ l,e i) := by
    rw [Finset.sum_div,mul_sum,← sum_add_distrib]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi =>
      signed_row (hx i) (he i) (hg i hi))
  rw [← hall,sum_union hl] at hG
  apply abs_le.mpr
  constructor <;> linarith only [hG,hΓ,(abs_le.mp hs).1,(abs_le.mp hs).2, ht l,ht u,
    sum_nonneg (s := u) fun i _ => hx i]

end Six.SyncJoin
