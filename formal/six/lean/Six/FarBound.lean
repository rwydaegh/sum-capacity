import Six.EulerHeat

/-! The two entropy estimates at and above scaled power 4097. -/
noncomputable section
namespace Six.Euler
open Real

variable {n : ℕ} {a b g P q R : ℝ} {i j : Row}

structure Far (g P q : ℝ) : Prop where
  hg : 0 < g
  hP : 0 ≤ P
  large : 4096*g ≤ q
  upper : q ≤ cap g
  private_le : q ≤ x g P

theorem Far.pos (h : Far g P q) : 0 < q := by linarith [h.hg,h.large]

theorem Far.one (h : Far g P q) : q ≤ 1 := by
  have hg := h.hg
  apply h.upper.trans
  rw [cap, div_le_one (by positivity)]
  linarith

theorem Far.heat (h : Far g P q) : g*(1+q)+q/64 ≤ q/60 := by
  linarith [h.hg,h.large, mul_le_mul_of_nonneg_left h.one h.hg.le]

theorem Far.divergence (h : Far g P q) :
    2 + weight g q + g/(q/64)*(1+q) ≤ 1+33/(32*q) := by
  have hq := h.pos
  have hg := h.hg
  rw [weight_add hq]
  field_simp
  linarith only [mul_le_mul_of_nonneg_left h.one hg.le, h.large, h.one]

theorem Far.moment (h : Far g P q) :
    g/A g q + g/(q/64) ≤ 1/32 ∧ 1/B g P q ≤ 1/32 := by
  have hq := h.pos
  have hg := h.hg
  have ha := A_pos hg hq
  have hb := B_pos hg h.hP hq
  have ha' : g/A g q ≤ 1/4096 := by
    rw [div_le_div_iff₀ ha (by norm_num)]
    unfold A
    linarith only [h.large, show 0 < g*(1+q) by positivity]
  have hb' : 1/B g P q ≤ g/A g q := by
    rw [div_le_div_iff₀ hb ha]
    have hx := h.private_le
    unfold B A
    unfold x at hx
    linarith only [hx]
  have hd : g/(q/64) ≤ 1/64 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [h.large]
  exact ⟨by linarith, by linarith⟩

def transfer (g q : ℝ) (i : Row) := g/(q/64) * ((1+q)*i.D+i.ell)

structure Coarse (g P q : ℝ) (i j : Row) : Prop where
  clean : i.clean ≤ i.input
  cost : i.input + i.other + i.ell/32 ≤ 2*i.clean
  own : i.extra = i.ell/B g P q + i.other - i.clean
  D : 0 ≤ i.D
  ell : 0 ≤ i.ell
  comparison : (1 + 33/(32*q))*i.D ≤ i.E + transfer g q j

theorem Coarse.penalty_le (h : Far g P q) (hi : Coarse g P q i j) :
    penalty g q i ≤ transfer g q j - transfer g q i := by
  have hw := weight_nonneg h.hg h.pos h.upper
  have he : i.extra ≤ 0 := by
    have hu := mul_le_mul_of_nonneg_right h.moment.2 hi.ell
    rw [one_div, inv_mul_eq_div] at hu
    linarith only [hi.own, hi.cost, hi.clean, hu]
  have hD := mul_le_mul_of_nonneg_right h.divergence hi.D
  have hl := mul_le_mul_of_nonneg_right h.moment.1 hi.ell
  have hc := hi.comparison
  unfold penalty transfer
  unfold transfer at hc
  linarith only [hD, hl, hc, hi.cost, mul_nonpos_of_nonneg_of_nonpos hw he]

theorem far_total {u v : Word n} (h : Far g P q) (hm : Match g P q R)
    (hi : Bounds g P q a u v i j) (hj : Bounds g P q b v u j i)
    (ci : Coarse g P q i j) (cj : Coarse g P q j i) :
    total a b g u v ≤ 2*n*R := by
  apply total_le (weight_nonneg h.hg h.pos h.upper) hm hi hj
  linarith only [ci.penalty_le h, cj.penalty_le h]

theorem large_x (hg : 0 < g) (hm : 4097 ≤ g^2 * P) :
    4096*g ≤ x g P := by
  unfold x
  linarith only [sq_nonneg g, mul_le_mul_of_nonneg_left hm hg.le]

theorem large_cap (hg : 0 < g) (hs : g ≤ 1/8192) : 4096*g ≤ cap g := by
  rw [cap, le_div_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left hs hg.le]

theorem far_fifth (hg : 0 < g) (hP : 0 ≤ P) (hm : 4097 ≤ g^2*P)
    (hs : P ≤ star g) : Far g P (x g P) :=
  ⟨hg,hP,large_x hg hm,(x_le_cap_iff hg).mpr hs,le_rfl⟩

theorem far_sixth (hg : 0 < g) (hg' : g ≤ 1/8192) (hP : 0 ≤ P)
    (hs : star g ≤ P) : Far g P (cap g) :=
  ⟨hg,hP,large_cap hg hg',le_rfl,(cap_le_x_iff hg).mpr hs⟩

end Six.Euler
