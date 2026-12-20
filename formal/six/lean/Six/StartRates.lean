import Six.Gaussian
import Six.LowContact

/-! The three private-message regimes. One symmetric Gaussian phase and
a pair of exchanged single-sender phases give the line joining the two
contacts. Both pure schemes and the silent code are included. -/

noncomputable section

namespace Six.StartRates

open Letters GaussianRows Real

variable {a b g P p s α θ A B : ℝ}

/-- The simultaneous private phase is priced per unit of scaled power. -/
theorem noise_price (hg : 0 < g) (hp : 0 ≤ p) (α : ℝ) :
    noise g (p/g) = -log g + α*(g*p) + WL g α p / 2 := by
  have he : ((1+g)*p+g)/(1+p) = g * (1+(p/g)/(1+g*(p/g))) := by
    rw [mul_div_cancel₀ _ hg.ne']
    field_simp
    ring
  unfold noise WL
  rw [he, log_mul hg.ne' (by positivity)]
  ring

/-- The active sender transmits with twice the time-averaged power. -/
theorem division_price (hg : 0 < g) (hs : 0 ≤ s) (α : ℝ) :
    division (s/(2*g^2)) = -log g + α*(s/2) + solo g α s / 2 := by
  have he : 1 + 2*(s/(2*g^2)) = (s+g^2)/g^2 := by field_simp; ring
  unfold division solo
  rw [he, log_div (by positivity) (by positivity), log_pow]
  push_cast
  ring

/-- Equal contact prices give a schedule at every intervening power.
This also covers coinciding contacts. -/
theorem affine_schedule (hg : 0 < g) (hp : 0 ≤ p) (htie : WL g α p = solo g α s)
    (hL : g*p ≤ g^2*P) (hS : g^2*P ≤ s/2) :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧
      (1-θ)*(p/g) + θ*(s/(2*g^2)) = P ∧
      (1-θ)*noise g (p/g) + θ*division (s/(2*g^2)) =
        -log g + α*(g^2*P) + WL g α p / 2 := by
  obtain ⟨w, θ, hw, hθ, hsum, hpow⟩ :=
    (Convex.mem_Icc (hL.trans hS)).mp (show g^2*P ∈ Set.Icc (g*p) (s/2) from ⟨hL,hS⟩)
  have hs : 0 ≤ s := by linarith only [(mul_nonneg hg.le hp).trans (hL.trans hS)]
  refine ⟨θ, hθ, by linarith only [hsum,hw], ?_, ?_⟩
  · rw [show 1-θ = w by linarith only [hsum]]
    field_simp
    linear_combination 2 * hpow
  · rw [noise_price hg hp α, division_price hg hs α, ← htie]
    rw [← hpow, show 1-θ = w by linarith only [hsum]]
    linear_combination (-log g + WL g α p / 2) * hsum

/-- Every decoded row for one receiver has the same value when
both messages are private. -/
theorem private_J (g p q : ℝ) : Gaussian.J g p q p q = 0 := by
  simp only [Gaussian.J, Rows.S, Rows.T, Rows.D, rows]
  ring

theorem private_D (hg : 0 ≤ g) (hA : 0 ≤ A) : (rows g A A A A).D = 2*noise g A := by
  have he : 1 + A/(1+g*A) = (1+A+g*A)/(1+g*A) := by
    field_simp
    ring
  simp only [Rows.D, rows, f, noise, he, add_zero]
  rw [log_div (by positivity) (by positivity)]
  ring

theorem single_D (g B : ℝ) : (rows g (2*B) 0 (2*B) 0).D = 2*division B := by
  simp [Rows.D, rows, f, division]
  ring

theorem silence (a b : ℝ) : Achieves a b 0 0 := by
  simpa only [Achieves, zero_div] using Operational.zero_mem a b le_rfl le_rfl

private theorem zero_mixture (hA : 0 ≤ A) (hB : 0 ≤ B) (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (h : (1-θ)*A + θ*B = 0) :
    (1-θ)*noise g A + θ*division B = 0 := by
  have ha := mul_nonneg (sub_nonneg.mpr hθ1) hA
  have hb := mul_nonneg hθ hB
  have hx : (1-θ)*noise g A = 0 := by
    rcases mul_eq_zero.mp (show (1-θ)*A = 0 by linarith only [h,ha,hb]) with hx | hx
    · rw [hx, zero_mul]
    · simp [hx, noise]
  have hy : θ*division B = 0 := by
    rcases mul_eq_zero.mp (show θ*B = 0 by linarith only [h,ha,hb]) with hy | hy
    · rw [hy, zero_mul]
    · simp [hy, division]
  simp [hx, hy]

/-- A fraction `θ` of channel uses goes to time division at per-user
budget `B`. The simultaneous phase uses power `A` at each sender. -/
theorem achieve_mixture (ha : a^2 = g) (hb : b^2 = g) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    Achieves a b ((1-θ)*A + θ*B) ((1-θ)*noise g A + θ*division B) := by
  have hP := add_nonneg (mul_nonneg (sub_nonneg.mpr hθ1) hA) (mul_nonneg hθ hB)
  rcases hP.eq_or_lt with h | h
  · rw [zero_mixture hA hB hθ hθ1 h.symm, ← h]
    exact silence a b
  have hg : 0 ≤ g := ha ▸ sq_nonneg a
  have hpow : (1-θ)*A + θ/2*(2*B + 0) ≤ (1-θ)*A + θ*B := by
    exact le_of_eq (by ring)
  have htie : (1-θ)*Gaussian.J g A A A A + θ*Gaussian.J g (2*B) 0 (2*B) 0 = 0 := by
    simp only [private_J, mul_zero, add_zero]
  have hach := Gaussian.achieve_tie ha hb h hθ hθ1 hA le_rfl (by positivity : 0 ≤ 2*B)
    le_rfl le_rfl le_rfl hpow htie
  rw [private_D hg hA, single_D] at hach
  convert hach using 1
  ring

/-- First branch, including the silent code at zero power. -/
theorem achieve_noise (ha : a^2 = g) (hb : b^2 = g) (hP : 0 ≤ P) :
    Achieves a b P (noise g P) := by
  simpa using achieve_mixture ha hb hP hP (θ := 0) le_rfl zero_le_one

/-- Second branch. Only the tie and bracketing inequalities are needed
from the scalar contact construction. -/
theorem achieve_affine (ha : a^2 = g) (hb : b^2 = g) (hg : 0 < g) (hp : 0 ≤ p)
    (htie : WL g α p = solo g α s) (hL : g*p ≤ g^2*P) (hS : g^2*P ≤ s/2) :
    Achieves a b P (-log g + α*(g^2*P) + WL g α p / 2) := by
  obtain ⟨θ, hθ, hθ1, hpow, hrate⟩ := affine_schedule hg hp htie hL hS
  have hs : 0 ≤ s := by linarith only [(mul_nonneg hg.le hp).trans (hL.trans hS)]
  rw [← hrate, ← hpow]
  exact achieve_mixture ha hb (by positivity) (by positivity) hθ hθ1

/-- Third branch with both senders active for half the time. -/
theorem achieve_division (ha : a^2 = g) (hb : b^2 = g) (hP : 0 ≤ P) :
    Achieves a b P (division P) := by
  simpa using achieve_mixture ha hb hP hP (θ := 1) zero_le_one le_rfl

/-- For positive power the comparison with time division reduces to
the sign of an affine function of scaled power. -/
theorem division_lt_noise_iff (hg : 0 ≤ g) (hP : 0 < P) :
    division P < noise g P ↔ 0 < 1 - 2*g - 2*g^2*P := by
  have he : 1 + P/(1+g*P) = (1+P+g*P)/(1+g*P) := by
    field_simp
    ring
  have hlog : 2*log (1 + P/(1+g*P)) = log ((1 + P/(1+g*P))^2) := by
    rw [log_pow]
    norm_num
  unfold division noise
  rw [div_lt_iff₀' (by norm_num : (0:ℝ) < 2), hlog,
    log_lt_log_iff (by positivity) (by positivity), he, div_pow,
    lt_div_iff₀ (by positivity), ← sub_pos,
    show (1+P+g*P)^2-(1+2*P)*(1+g*P)^2 = P^2*(1-2*g-2*g^2*P) by ring]
  exact mul_pos_iff_of_pos_left (by positivity)

/-- The tangent to the time-division sum is a strict upper bound
away from the contact. This comparison holds on either side. -/
theorem division_lt_tangent (hg : 0 < g) (hα : 0 < α) (hstat : s = 1/α-g^2)
    (hP : 0 ≤ P) (hne : g^2*P ≠ s/2) :
    division P < -log g + α*(g^2*P) + solo g α s / 2 := by
  have hs : 0 < s+g^2 := by rw [hstat, sub_add_cancel]; positivity
  have he : α*(s+g^2) = 1 := by rw [hstat, sub_add_cancel]; field_simp
  have ht : (g^2 + 2*g^2*P)/(s+g^2) ≠ 1 := by
    intro ht
    rw [div_eq_iff hs.ne'] at ht
    apply hne
    linarith only [ht]
  have h := log_lt_sub_one_of_pos (by positivity) ht
  have hq : (g^2 + 2*g^2*P)/(s+g^2) = α*(g^2 + 2*g^2*P) := by
    rw [div_eq_iff hs.ne']
    linear_combination -(g^2 + 2*g^2*P) * he
  rw [log_div (by positivity) hs.ne', hq,
    show g^2 + 2*g^2*P = g^2*(1+2*P) by ring, log_mul (by positivity) (by positivity),
    log_pow] at h
  push_cast at h
  unfold division solo
  linarith only [h, he]

/-- The first two formulas meet at the private contact. -/
theorem noise_eq_affine (hg : 0 < g) (hp : 0 ≤ p) (hL : g^2*P = g*p) (α : ℝ) :
    noise g P = -log g + α*(g^2*P) + WL g α p / 2 := by
  have he : P = p/g := by
    rw [eq_div_iff hg.ne']
    apply mul_left_cancel₀ hg.ne'
    linear_combination hL
  rw [hL, he]
  exact noise_price hg hp α

/-- The second and third formulas meet at the single-sender contact. -/
theorem division_eq_affine (hg : 0 < g) (h : LowContact g α p s) (hS : g^2*P = s/2) :
    division P = -log g + α*(g^2*P) + WL g α p / 2 := by
  have he : P = s/(2*g^2) := by
    rw [eq_div_iff (by positivity)]
    linear_combination 2 * hS
  rw [hS, he, h.price]
  exact division_price hg h.single_pos.le α

theorem division_lt_affine (hg : 0 < g) (h : LowContact g α p s) (hP : 0 ≤ P)
    (hS : g^2*P < s/2) :
    division P < -log g + α*(g^2*P) + WL g α p / 2 := by
  rw [h.price]
  exact division_lt_tangent hg h.slope_pos h.single hP hS.ne

/-- Strictness at the private contact follows from the tangent inequality.
The sign criterion then propagates it to every smaller positive power. -/
theorem division_lt_noise (hg : 0 < g) (h : LowContact g α p s) (hP : 0 < P)
    (hL : g^2*P ≤ g*p) : division P < noise g P := by
  have hp := h.private_pos
  have hp' : 0 < p/g := div_pos hp hg
  have he : g^2*(p/g) = g*p := by field_simp
  have ht : division (p/g) < noise g (p/g) := by
    rw [noise_eq_affine hg hp.le he α]
    exact division_lt_affine hg h hp'.le (he.trans_lt h.ordered)
  rw [division_lt_noise_iff hg.le hp'] at ht
  rw [division_lt_noise_iff hg.le hP]
  linarith only [ht, he, hL]

/-- For every positive budget below the second contact, a private
Gaussian scheme strictly improves on taking turns. -/
theorem division_lt_capacity (ha : a^2 = g) (hb : b^2 = g) (hg : 0 < g)
    (h : LowContact g α p s) (hP : 0 < P) (hS : g^2*P < s/2) :
    division P < Operational.sumCapacity a b P P := by
  obtain ⟨R, hR, hlt⟩ : ∃ R, Achieves a b P R ∧ division P < R := by
    rcases le_total (g^2*P) (g*p) with hL | hL
    · exact ⟨_, achieve_noise ha hb hP.le, division_lt_noise hg h hP hL⟩
    · exact ⟨_, achieve_affine ha hb hg h.private_pos.le h.price hL hS.le,
        division_lt_affine hg h hP.le hS⟩
  have hc : R/2 + R/2 ≤ Operational.sumCapacity a b P P := Operational.le_sumCapacity a b hR
  linarith only [hlt, hc]

end Six.StartRates
