import Six.Joins
import Six.LeftEdge

/-! Price bounds below the interval of common messages. We use both
gaps across the time-division interval. At its lower endpoint the
shared block alone supplies the loss for the smaller power budgets. -/

noncomputable section

namespace Six.Joins

open Real Set Letters.Operational

variable {g δ a b P q v : ℝ} {D : Plan g}

/-- Scalar controls at one positive gain. -/
structure Lower (δ : ℝ) (D : Plan g) : Prop where
  small : g < 1/10000
  radius : δ < 1/100
  energy : 2*g*D.p ≤ 1/4
  bottom : 2 ≤ D.s₀
  width : √g ≤ 2*D.mMinus-D.s₀
  left : ∀ v ∈ Icc D.s₀ (2*D.mMinus), ∃ Z R : ℝ,
      Near δ g (1/(v+g^2)) ((v+g)/K g v) Z R v 0 ∧
      (2*D.mMinus-v)/(2*exp 1) ≤ solo g (1/(v+g^2)) v -
        WA g (1/(v+g^2)) ((v+g)/K g v) Z R

theorem Lower.contact (C : Lower δ D) :
    ∃ Z R : ℝ, Near δ g D.α₀ ((D.s₀+g)/K g D.s₀) Z R D.s₀ 0 ∧
      √g/16 ≤ WL g D.α₀ D.p - WA g D.α₀ ((D.s₀+g)/K g D.s₀) Z R := by
  obtain ⟨Z,R,hn,hgap⟩ := C.left D.s₀ ⟨le_rfl, by linarith [C.width,sqrt_nonneg g]⟩
  have he : 1/(D.s₀+g^2) = D.α₀ := by simp [D.low.single]
  rw [he] at hn hgap
  refine ⟨Z,R,hn,?_⟩
  rw [D.low.price]
  apply le_trans _ hgap
  rw [div_le_div_iff₀ (by norm_num : (0:ℝ) < 16) (by positivity)]
  linarith only [C.width,mul_le_mul_of_nonneg_left
    (show 2*exp 1 ≤ 16 by linarith [exp_one_lt_d9]) (sqrt_nonneg g)]

private theorem small_energy {α : ℝ} (hg : 0 < g) (hg' : g < 1/10000)
    (hα : 1/4 ≤ α) (hq : 0 ≤ q) (he : α*g*((1+g)*q+g)*(1+q) = 1) :
    2*g*q ≤ 1 := by
  have hi : g*q^2 ≤ 4 := by
    have hu : (1/4)*g*q*q ≤ α*g*((1+g)*q+g)*(1+q) := by
      have hh : q ≤ (1+g)*q+g := by nlinarith
      gcongr
      linarith
    linarith only [he,hu]
  nlinarith only [mul_le_mul_of_nonneg_left hi hg.le,hg',sq_nonneg (2*g*q-1)]

theorem Lower.division_gap (C : Lower δ D) (hv : v ∈ Icc D.s₀ (2*D.mMinus))
    (hα : 1/(v+g^2) ∈ Icc (1/4:ℝ) 10) :
    (v-D.s₀)/16 ≤ solo g (1/(v+g^2)) v -
      WL g (1/(v+g^2)) (LowContact.power g (1/(v+g^2))) := by
  obtain ⟨_,_,hn,_⟩ := C.contact
  have h₀ := (slope_range C.radius hn).1
  obtain ⟨hpos,hp⟩ := LowContact.compact_power D.pos (by linarith [C.small]) hα
  have hp' := zero_le_one.trans hp.le
  have hc := small_energy D.pos C.small hα.1 hp' (LowContact.stationary_power D.pos hpos.1)
  have he : v = 1/(1/(v+g^2))-g^2 := by simp
  apply le_trans _ (LowContact.division_gap D.pos D.low hpos.1 he hp')
  rw [div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_right ?_ (sub_nonneg.mpr hv.1)
  calc
    (16:ℝ)⁻¹ = 1*(1/4)*(1/4) := by norm_num
    _ ≤ _ := by
      have hq : 1 ≤ D.s₀ - 2*g*LowContact.power g (1/(v+g^2)) := by
        linarith only [C.bottom,hc]
      exact mul_le_mul (mul_le_mul hq h₀ (by norm_num) (by linarith only [hq]))
        hα.1 (by norm_num) (mul_nonneg (by linarith only [hq]) D.low.slope_pos.le)

theorem Lower.division_support (C : Lower δ D) (H : Comparison δ g)
    (ha : a^2 = g) (hb : b^2 = g) (hv : v ∈ Icc D.s₀ (2*D.mMinus)) :
    Supports a b g (1/(v+g^2)) (solo g (1/(v+g^2)) v) := by
  obtain ⟨Z,R,hn,hgap⟩ := C.left v hv
  have hα := slope_range C.radius hn
  obtain ⟨hpos,hp⟩ := LowContact.compact_power D.pos (by linarith [C.small]) hα
  have hB := H ha hb hn le_rfl hα.2 (zero_le_one.trans hp.le)
    (LowContact.stationary_power D.pos hpos.1)
  have hv' := D.low.single_pos.trans_le hv.1
  rw [LeftEdge.WS_eq_solo D.pos.le hv'] at hB
  have hL := C.division_gap hv hα
  have hA : (2*D.mMinus-v)/16 ≤ solo g (1/(v+g^2)) v -
      WA g (1/(v+g^2)) ((v+g)/K g v) Z R :=
    (div_le_div_of_nonneg_left (sub_nonneg.mpr hv.2) (by positivity)
      (by linarith [exp_one_lt_d9] : 2*exp 1 ≤ 16)).trans hgap
  exact hB.supports le_rfl (by linarith only [hv.2,hA])
    (by linarith only [hv.1,hL]) (by linarith only [hL,hA,C.width]) le_rfl (by simp)

theorem Lower.affine_support (C : Lower δ D) (H : Comparison δ g)
    (ha : a^2 = g) (hb : b^2 = g) :
    Supports a b g D.α₀ (WL g D.α₀ D.p) := by
  have hs := C.division_support H ha hb
    (show D.s₀ ∈ Icc D.s₀ (2*D.mMinus) from ⟨le_rfl, by linarith [C.width,sqrt_nonneg g]⟩)
  have he : 1/(D.s₀+g^2) = D.α₀ := by simp [D.low.single]
  rwa [he, ← D.low.price] at hs

theorem Lower.private_support (C : Lower δ D) (H : Comparison δ g)
    (ha : a^2 = g) (hb : b^2 = g) (hq : 0 ≤ q) (hqp : q ≤ D.p)
    (h : 1 < 4*g*(1+q)^2) :
    Supports a b g (LowContact.den g q)⁻¹ (WL g (LowContact.den g q)⁻¹ q) := by
  obtain ⟨Z,R,hn,hgap⟩ := C.contact
  obtain ⟨hl,hu⟩ := LowContact.noisy_complement D.pos D.small D.low hq hqp h
  have hd := LowContact.den_pos D.pos hq
  have he : (LowContact.den g q)⁻¹*g*((1+g)*q+g)*(1+q) = 1 := by
    simpa only [LowContact.den, mul_assoc] using inv_mul_cancel₀ hd.ne'
  have hB := H ha hb hn hl hu hq he
  rw [LeftEdge.WS_eq_solo D.pos.le D.low.single_pos, ← D.low.price] at hB
  exact hB.supports le_rfl (by linarith [sqrt_nonneg g]) le_rfl (by simpa using hgap)
    hl (LowContact.frozen_quarter D.pos D.low C.energy hl hq he)

theorem Lower.private_capacity (C : Lower δ D) (H : Comparison δ g)
    (ha : a^2 = g) (hb : b^2 = g) (hP : 0 ≤ P) (hm : g^2*P ≤ D.mL) :
    sumCapacity a b P P = noise g P := by
  rcases le_or_gt (4*g*(1+g*P)^2) 1 with h|h
  · exact Noisy.capacity ha hb D.pos hP h
  have hp := mul_nonneg D.pos.le hP
  have hqp : g*P ≤ D.p := by
    apply le_of_mul_le_mul_left _ D.pos
    rw [← mul_assoc, ← sq]
    exact hm
  exact Noisy.capacity_of_price ha hb D.pos hP (inv_pos.mpr (LowContact.den_pos D.pos hp)).le
    (C.private_support H ha hb hp hqp h)

end Six.Joins

