import Six.NoisyShift
import Six.HeatFlow
import Six.StartRates

/-! The simultaneous private phase is optimal when 4g(1+gP)^2 ≤ 1.
The comparison uses arbitrary centered finite words with no restrictions
on the dependence between coordinates. -/

noncomputable section

namespace Six.Noisy

open Letters Letters.Operational Real NoisyShift

variable {n : ℕ} (x y : Word n) {a b g p α P : ℝ}

/-- The whole power penalty is the linear correction to the Gaussian
reference entropy. In particular no equality of input energies is needed. -/
theorem price_identity (ha : a^2 = g) (hb : b^2 = g) (hg : 0 < g) (hp : 0 ≤ p)
    (hα : α*g*((1+g)*p+g)*(1+p) = 1) :
    Φ a b g α x y = n*WL g α p +
      (x.D 1 (1+p) + y.D 1 (1+p)) -
      ((x.join y a).D g (p+g*(1+p)) + (y.join x b).D g (p+g*(1+p))) := by
  have hk : p+g*(1+p) = (1+g)*p+g := by ring
  have hp' : 0 < (1+g)*p+g := by positivity
  have hc : 0 < 1+p := by positivity
  have hal : α*g = 1 / (((1+g)*p+g)*(1+p)) := by
    exact (eq_div_iff (by positivity)).mpr (by rw [← mul_assoc, hα])
  rw [hk]
  unfold Φ raw WL Word.D
  rw [x.energy_join, y.energy_join, ha, hb, log_div hp'.ne' hc.ne', hal]
  field_simp
  ring

/-- After replacing the interference, the total variance of the new noise
is one half. The remaining half is used in the contraction estimate. -/
theorem one_output (ha : a^2 = g)
    (hg : 0 < g) (hp : 0 ≤ p) (hd : 0 < 1/2-g*(1+p)) :
    (1+p)/(p+1/2)*x.D 1 (1+p) ≤ (x.join y a).D g (p+g*(1+p)) +
      (g*(1+p)/(1/2-g*(1+p)))*y.D 1 (1+p) := by
  have hr := replacement x y ha hg (show 0 < 1+p by positivity)
    hd (show 0 < p+g*(1+p) by positivity)
  rw [add_sub_cancel, add_assoc p, add_sub_cancel] at hr
  have hf := x.D_contraction hp (show (0:ℝ) < 1/2 by norm_num) (show (1:ℝ)/2 ≤ 1 by norm_num)
  rw [add_comm p 1] at hf
  calc
    _ ≤ x.D (1/2) (p+1/2) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < p+1/2), mul_comm _ (p+1/2)]
      exact hf
    _ ≤ _ := hr.trans_eq (by ring)

/-- The extra contraction for one user pays the displacement of the
other user's interference. Both signs can be chosen independently. -/
theorem divergence_sum
    (ha : a^2 = g) (hb : b^2 = g) (hg : 0 < g) (hp : 0 ≤ p)
    (h : 4*g*(1+p)^2 ≤ 1) :
    x.D 1 (1+p) + y.D 1 (1+p) ≤
      (x.join y a).D g (p+g*(1+p)) + (y.join x b).D g (p+g*(1+p)) := by
  have hd : 0 < 1/2-g*(1+p) := by
    nlinarith only [h, show 0 ≤ g*p*(1+p) by positivity]
  have hcoef : 1 + g*(1+p)/(1/2-g*(1+p)) ≤ (1+p)/(p+1/2) := by
    calc
      _ = (1/2)/(1/2-g*(1+p)) := by
        apply (eq_div_iff hd.ne').mpr
        rw [add_mul, div_mul_cancel₀ _ hd.ne']
        ring
      _ ≤ _ := (div_le_div_iff₀ hd (by positivity)).mpr (by linarith only [h])
  have hxy := add_le_add (one_output x y ha hg hp hd) (one_output y x hb hg hp hd)
  have he := mul_le_mul_of_nonneg_right hcoef
    (add_nonneg (x.D_nonneg one_pos (by positivity : 0 < 1+p))
      (y.D_nonneg one_pos (by positivity : 0 < 1+p)))
  linarith only [he, hxy]

theorem price_bound
    (ha : a^2 = g) (hb : b^2 = g) (hg : 0 < g) (hp : 0 ≤ p)
    (h : 4*g*(1+p)^2 ≤ 1) (hα : α*g*((1+g)*p+g)*(1+p) = 1) :
    Φ a b g α x y ≤ n*WL g α p := by
  rw [price_identity x y ha hb hg hp hα]
  exact sub_le_iff_le_add.mpr (add_le_add le_rfl (divergence_sum x y ha hb hg hp h))

/-- A private Gaussian price bound suffices at its own budget. -/
theorem capacity_of_price (ha : a^2 = g) (hb : b^2 = g) (hg : 0 < g) (hP : 0 ≤ P)
    (hα : 0 ≤ α) (hword : ∀ n : ℕ, 0 < n → ∀ x y : Word n,
      Φ a b g α x y ≤ n*WL g α (g*P)) :
    sumCapacity a b P P = noise g P := by
  apply le_antisymm
  · have hn := StartRates.noise_price hg (mul_nonneg hg.le hP) α
    rw [mul_div_cancel_left₀ _ hg.ne', show g*(g*P) = g^2*P by ring] at hn
    rw [hn]
    exact price ha hb hg hα hP hword
  · have hl := le_sumCapacity a b (StartRates.achieve_noise ha hb hP)
    simpa only [add_halves] using hl

/-- Classical noisy interference, including equality and zero power. -/
theorem capacity (ha : a^2 = g) (hb : b^2 = g) (hg : 0 < g) (hP : 0 ≤ P)
    (h : 4*g*(1+g*P)^2 ≤ 1) :
    sumCapacity a b P P = noise g P := by
  let p := g*P
  have hp : 0 ≤ p := mul_nonneg hg.le hP
  let α := 1/(g*((1+g)*p+g)*(1+p))
  have hα : α*g*((1+g)*p+g)*(1+p) = 1 := by
    unfold α
    field_simp
  apply capacity_of_price ha hb hg hP (by unfold α; positivity : 0 ≤ α)
  exact fun _ _ x y => price_bound x y ha hb hg hp h hα

end Six.Noisy

