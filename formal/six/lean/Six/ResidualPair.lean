import Six.FineDecayBlocks
import Six.FineTensor
import Six.NoisyShift

/-! Gaussian replacement inside a pair of posterior classes. Both
replacement errors are absorbed together. All divergences are doubled
and refer to the whole finite word. -/

noncomputable section
namespace Six.ResidualPair

open Letters.Channel Letters.ShiftLaw Real

variable {n : ℕ} (u v : Word n) {a b g x B r δ s t : ℝ}

theorem order (hx : 0 ≤ x) (hr : 0 < r) (ht : r ≤ t) :
    u.D t (x+t) ≤ u.D r (x+r) := by
  apply (mul_le_mul_iff_right₀ (add_pos_of_nonneg_of_pos hx hr)).mp
  exact (mul_le_mul_of_nonneg_right (add_le_add_right ht x)
    (u.D_nonneg (hr.trans_le ht) (add_pos_of_nonneg_of_pos hx (hr.trans_le ht)))).trans
      (u.D_contraction hx hr ht)

theorem decay (hg : 0 < g) (hx : 0 ≤ x) (hxb : x ≤ B*g) (hB : 0 ≤ B)
    (hr : 0 < r) (hd : 0 ≤ δ) (hd1 : δ ≤ 1) (hsmall : 3*B*g ≤ δ*r)
    (hs : 0 < s) (hsb : s ≤ B*g) (ht : r ≤ t)
    (hu : Heat.Correlation u.p (units (√r) u.X) δ) :
    u.D t (x+t) ≤ (16*B/r)*δ*g*u.D s (x+s) := by
  let e := EuclideanSpace.basisFun (Fin n) ℝ
  have h := HeatBlocks.fine_decay_uniform e u.p u.X (fun _ => x) (fun _ => s)
    (fun _ => t) hB hg hr hd1 hsmall (fun _ => hx) (fun _ => hxb)
    (fun _ => hs) (fun _ => hsb) (fun _ => ht) hd le_rfl u.centered hu
  rw [HeatBlocks.D_isotropic e _ _ x (hr.trans_le ht),
    HeatBlocks.D_isotropic e _ _ x hs] at h
  rw [u.D_eq_heat, u.D_eq_heat]
  exact h

private theorem side (ha : a^2 = g) (hg : 0 < g) (hx : 0 ≤ x) (hxb : x ≤ B*g)
    (hB : 3 ≤ B) (hr : 0 < r) (hr1 : r ≤ 1) (hd : 0 < δ) (hd1 : δ ≤ 1)
    (hsmall : 64*B*g ≤ δ*r)
    (hu : Heat.Correlation u.p (units (√r) u.X) δ) :
    u.D r (x+r) ≤ (16*B/r)*δ*g*((u.join v a).D g (x+g*(1+x)) +
      (1+x)*v.D r (x+r)) := by
  have hB0 : 0 ≤ B := by linarith
  have hx1 : x ≤ 1 := by
    linarith only [hxb,hsmall,mul_le_of_le_one_left hr.le hd1,hr1]
  have hs : g*(1+x)+g ≤ B*g := by
    linarith only [mul_le_mul_of_nonneg_left hx1 hg.le, mul_le_mul_of_nonneg_right hB hg.le]
  have hf := decay u hg hx hxb hB0 hr hd.le hd1
    (by linarith only [hsmall,mul_nonneg hB0 hg.le]) (by positivity) hs le_rfl hu
  have he := NoisyShift.replacement u v ha hg (show 0 < 1+x by positivity) hg
    (show 0 < x+g*(1+x) by positivity)
  rw [div_self hg.ne', one_mul, add_assoc x, add_comm 1 x] at he
  rw [add_comm 1 x] at hf ⊢
  exact hf.trans (mul_le_mul_of_nonneg_left
    (he.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (order v hx hr hr1) (by positivity)))) (by positivity))

/-- The two signs are arbitrary, and the bound is uniform over all
heats from the label heat onwards. -/
theorem pair (ha : a^2 = g) (hb : b^2 = g) (hg : 0 < g) (hx : 0 ≤ x)
    (hxb : x ≤ B*g) (hB : 3 ≤ B) (hr : 0 < r) (hr1 : r ≤ 1) (hd : 0 < δ)
    (hd1 : δ ≤ 1) (hsmall : 64*B*g ≤ δ*r) (ht : r ≤ t)
    (hu : Heat.Correlation u.p (units (√r) u.X) δ)
    (hv : Heat.Correlation v.p (units (√r) v.X) δ) :
    u.D t (x+t) + v.D t (x+t) ≤ (32*B/r)*δ*g*
      ((u.join v a).D g (x+g*(1+x)) + (v.join u b).D g (x+g*(1+x))) := by
  have hB0 : 0 ≤ B := by linarith
  have hx1 : x ≤ 1 := by
    linarith only [hxb,hsmall,mul_le_of_le_one_left hr.le hd1,hr1]
  have hc : (16*B/r)*δ*g*(1+x) ≤ 1/2 := by
    calc
      _ ≤ (16*B/r)*1*g*2 := by
        gcongr
        linarith
      _ ≤ 1/2 := by
        field_simp
        linarith only [hsmall, mul_le_of_le_one_left hr.le hd1]
  have hD := add_nonneg (u.D_nonneg hr (show 0 < x+r by positivity))
    (v.D_nonneg hr (show 0 < x+r by positivity))
  refine (add_le_add (order u hx hr ht) (order v hx hr ht)).trans ?_
  rw [show 32*B/r = 2*(16*B/r) by ring]
  linarith only [mul_le_mul_of_nonneg_right hc hD,
    side u v ha hg hx hxb hB hr hr1 hd hd1 hsmall hu,
    side v u hb hg hx hxb hB hr hr1 hd hd1 hsmall hv]

/-- Later heat also contracts the divergence of each joined word.
The reference offset x(1+g) excludes the input heat g. -/
theorem joined (ha : a^2 = g) (hg : 0 < g) (hx : 0 ≤ x) (hxb : x ≤ B*g)
    (hB : 3 ≤ B) (hr : 0 < r) (hr1 : r ≤ 1) (hd : 0 < δ)
    (hd1 : δ ≤ 1) (hsmall : 64*B*g ≤ δ*r) (ht : 2*r ≤ t)
    (hu : Heat.Correlation u.p (units (√r) u.X) δ)
    (hv : Heat.Correlation v.p (units (√r) v.X) δ) :
    (u.join v a).D (g+t) (x+g*(1+x)+t) ≤
      (32*B/r)*δ*g*(u.join v a).D g (x+g*(1+x)) := by
  have hB0 : 0 ≤ B := by linarith
  have hg1 : g ≤ 1 := by
    linarith only [mul_le_mul_of_nonneg_right hB hg.le,hsmall,
      mul_le_of_le_one_left hr.le hd1,hr1]
  have hnew : x*(1+g) ≤ 2*B*g := by
    linarith only [mul_le_mul_of_nonneg_left hg1 hx,hxb]
  have hcorr := Heat.Correlation.join u v a hr hd.le hu hv
  rw [ha] at hcorr
  have hr' : r ≤ (1+g)*r := by linarith only [mul_nonneg hg.le hr.le]
  have hlate : (1+g)*r ≤ g+t := by
    linarith only [ht,hg,mul_le_mul_of_nonneg_right hg1 hr.le]
  have hc := decay (u.join v a) hg (by positivity) hnew (by positivity)
    (hr.trans_le hr') hd.le hd1
    (by linarith only [hsmall, mul_nonneg hB0 hg.le, mul_le_mul_of_nonneg_left hr' hd.le])
    hg (by linarith only [hg, mul_le_mul_of_nonneg_right hB hg.le]) hlate hcorr
  rw [show x*(1+g)+(g+t) = x+g*(1+x)+t by ring,
      show x*(1+g)+g = x+g*(1+x) by ring, show 16*(2*B) = 32*B by ring] at hc
  exact hc.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left (by positivity) hr hr') hd.le) hg.le)
    ((u.join v a).D_nonneg hg (by positivity)))

end Six.ResidualPair
