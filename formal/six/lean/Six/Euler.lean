import Six.Operational

/-! The two entropy comparisons above the fourth transition. -/
noncomputable section
namespace Six.Euler
open Real

variable {n : ℕ} {a b g P q R : ℝ}

def A (g q : ℝ) := q + g * (1 + q)
def B (g P q : ℝ) := q + g + g^2 * P
def cap (g : ℝ) := (1-g)/(1+g)

/-- Twice the coefficient λ in the manuscript. -/
def weight (g q : ℝ) := (1-g-(1+g)*q)/q

theorem A_pos (hg : 0 < g) (hq : 0 < q) : 0 < A g q := by
  unfold A
  positivity

theorem B_pos (hg : 0 < g) (hP : 0 ≤ P) (hq : 0 < q) : 0 < B g P q := by
  unfold B
  positivity

theorem weight_nonneg (hg : 0 < g) (hq : 0 < q) (hc : q ≤ cap g) :
    0 ≤ weight g q := by
  have h := (le_div_iff₀ (show 0 < 1+g by positivity)).mp hc
  exact div_nonneg (by linarith) hq.le

theorem weight_add (hq : 0 < q) : 2 + weight g q = (1-g)*(1+q)/q := by
  unfold weight
  field_simp
  ring

theorem A_fifth (g P : ℝ) : A g (x g P) = g^3 * H g P := by
  unfold A x H
  ring

theorem B_fifth (g P : ℝ) : B g P (x g P) = g^2 * H g P := by
  unfold B x H
  ring

theorem A_cap (hg : 0 < g) : A g (cap g) = 1 := by
  unfold A cap
  field_simp
  ring

theorem weight_cap (hg : 0 < g) : weight g (cap g) = 0 := by
  unfold weight cap
  rw [mul_div_cancel₀ _ (show 1+g ≠ 0 by positivity), sub_self, zero_div]

theorem x_star (hg : 0 < g) : x g (star g) = cap g := by
  unfold x star cap
  field_simp
  ring

theorem x_le_cap_iff (hg : 0 < g) : x g P ≤ cap g ↔ P ≤ star g := by
  rw [← x_star hg]
  unfold x
  exact (add_le_add_iff_right _).trans ((sub_le_sub_iff_right _).trans
    (mul_le_mul_iff_right₀ (pow_pos hg 3)))

theorem cap_le_x_iff (hg : 0 < g) : cap g ≤ x g P ↔ star g ≤ P := by
  rw [← x_star hg]
  unfold x
  exact (add_le_add_iff_right _).trans ((sub_le_sub_iff_right _).trans
    (mul_le_mul_iff_right₀ (pow_pos hg 3)))

/-- The moment coefficient and the constant term of the weighted sum. -/
structure Match (g P q R : ℝ) : Prop where
  slope : (1+g)/A g q - 2/(1+q) +
    weight g q * (1/B g P q - 1/(1+q)) = 0
  value : log (g * H g P) + log (A g q) - 2*log (1+q) - 2*log g +
    weight g q * (log (B g P q) - log (1+q) - log g) = (2+weight g q)*R

theorem fifth_match (hg : 0 < g) (hP : 0 ≤ P) (hq : 0 < x g P) :
    Match g P (x g P) (fifth g P) := by
  have hH : 0 < H g P := by unfold H; positivity
  constructor
  · have eq : B g P (x g P) = A g (x g P) / g := by
      rw [B_fifth, A_fifth]
      field_simp
    rw [eq]
    generalize x g P = t at *
    unfold A weight
    field_simp
    ring
  · rw [A_fifth, B_fifth, fifth, log_div (by positivity) (by positivity),
      log_mul hg.ne' hH.ne', log_mul (pow_pos hg 3).ne' hH.ne',
      log_mul (pow_pos hg 2).ne' hH.ne', log_pow, log_pow]
    push_cast
    ring

theorem sixth_match (hg : 0 < g) (hP : 0 ≤ P) :
    Match g P (cap g) (sixth g P) := by
  have hH : 0 < H g P := by unfold H; positivity
  have hc : 1+cap g = 2/(1+g) := by unfold cap; field_simp; ring
  constructor
  · rw [weight_cap hg, A_cap hg, hc, zero_mul, add_zero]
    field_simp
    ring
  · have h4 : log 4 = 2*log 2 := by
      rw [show (4:ℝ) = 2*2 by norm_num, log_mul (by norm_num) (by norm_num)]
      ring
    rw [weight_cap hg, zero_mul, A_cap hg, log_one, hc, sixth,
      log_div (by positivity) (by positivity), log_div (by positivity) (by positivity),
      log_mul hg.ne' hH.ne', log_mul hH.ne' (by positivity),
      log_mul (by norm_num : (4 : ℝ) ≠ 0) hg.ne', log_pow, h4]
    push_cast
    ring

/-- Scalar data for one sender and the receiver with the same index.
D is the divergence of its clean observation and E the conditional
output divergence. The two labels may coincide, in which case ℓ = 0. -/
structure Row where
  e : ℝ
  D : ℝ
  E : ℝ
  input : ℝ
  clean : ℝ
  other : ℝ
  ell : ℝ
  extra : ℝ

/-- Three distinct upper bounds for the same received entropy.
The moment correction e is signed. -/
structure Bounds (g P q a : ℝ) (u v : Word n) (i j : Row) : Prop where
  full : (u.join v a).H g ≤ n * log (g * H g P)
  clean : u.H 1 = n * log (1+q) + i.e/(1+q) + i.clean - i.D
  pair : (u.join v a).H g ≤ n * log (A g q) +
    (i.e + g*j.e + g*j.ell)/A g q - i.E + i.input + j.other
  own : (u.join v a).H g ≤ n * log (B g P q) + i.e/B g P q + i.clean + i.extra

def penalty (g q : ℝ) (i : Row) :=
  (2 + weight g q)*i.D - i.E + (i.input + i.other - 2*i.clean) +
    g/A g q*i.ell + weight g q*i.extra

theorem combine {u v : Word n} {i j : Row}
    (hw : 0 ≤ weight g q) (hm : Match g P q R)
    (hi : Bounds g P q a u v i j) (hj : Bounds g P q b v u j i) :
    (2+weight g q) * (total a b g u v - 2*n*R) ≤ penalty g q i + penalty g q j := by
  have hown := mul_le_mul_of_nonneg_left (add_le_add hi.own hj.own) hw
  have hpair := add_le_add (add_le_add hi.full hj.full) (add_le_add hi.pair hj.pair)
  have hc := congrArg (fun z => (2+weight g q)*z) (congrArg₂ (· + ·) hi.clean hj.clean)
  have hs := congrArg (fun z => (i.e + j.e)*z) hm.slope
  have hv := congrArg (fun z => (2*(n : ℝ))*z) hm.value
  unfold total raw penalty
  simp only [div_eq_mul_inv] at hown hpair hc hs ⊢
  linarith only [hown, hpair, hc, hs, hv]

theorem total_le {u v : Word n} {i j : Row}
    (hw : 0 ≤ weight g q) (hm : Match g P q R)
    (hi : Bounds g P q a u v i j) (hj : Bounds g P q b v u j i)
    (hcost : penalty g q i + penalty g q j ≤ 0) :
    total a b g u v ≤ 2*n*R := by
  apply sub_nonpos.mp
  exact nonpos_of_mul_nonpos_right ((combine hw hm hi hj).trans hcost) (by positivity)

end Six.Euler
