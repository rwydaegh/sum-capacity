import Six.StartRates
import Six.MiddleRates
import Six.EndRates
import Six.Curve
import Six.Tie

/-! The six achievable rates as one function of scaled power. The contact
and the curve are chosen once per gain, independently of the power and of
the signs of the cross coefficients. -/
noncomputable section

namespace Six

open Filter Real Set
open scoped Topology

/-- Scalar data at a fixed gain, with the low contact and the two ends of
the mixed branch separated. -/
structure Plan (g : ℝ) where
  α₀ : ℝ
  p : ℝ
  s₀ : ℝ
  α : Plane → ℝ
  h : Plane → ℝ
  z : Plane → ℝ
  r : Plane → ℝ
  s : Plane → ℝ
  t : Plane → ℝ
  low : LowContact g α₀ p s₀
  curve : Curve α h z r s t
  adm : Admissible α h z r s t g
  ordered : s₀/2 < budget z s t g 1
  lt_star : budget z s t g 0 < g^2 * star g
  small : g ≤ 1/100
  high : 5/2 ≤ budget z s t g 0
  separation : ∀ θ ∈ Icc (0:ℝ) 1, deriv (fun v => α (g,v)) θ +
    2 / (2 * budget z s t g θ + g^2)^2 * deriv (budget z s t g) θ < 0

namespace Plan

variable {g m a b P v : ℝ} (D : Plan g)

def mL := g * D.p
def mS := D.s₀ / 2
def mMinus := budget D.z D.s D.t g 1
def mPlus := budget D.z D.s D.t g 0
def mStar (_ : Plan g) := g^2 * star g

include D in
theorem pos : 0 < g := D.adm.pos

include D in
theorem lt_one : g < 1 := D.adm.lt_one

theorem mL_pos : 0 < D.mL := mul_pos D.pos D.low.private_pos

theorem mL_lt_mS : D.mL < D.mS := D.low.ordered

theorem mS_lt_mMinus : D.mS < D.mMinus := D.ordered

theorem mMinus_lt_mPlus : D.mMinus < D.mPlus :=
  D.adm.strictAnti (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_lt_one

theorem mPlus_lt_mStar : D.mPlus < D.mStar := D.lt_star

theorem transitions : 0 < D.mL ∧ D.mL < D.mS ∧ D.mS < D.mMinus ∧
    D.mMinus < D.mPlus ∧ D.mPlus < D.mStar :=
  ⟨D.mL_pos, D.mL_lt_mS, D.mS_lt_mMinus, D.mMinus_lt_mPlus, D.mPlus_lt_mStar⟩

/-- The fraction on the middle interval is the unique solution of the
power equation. Its value outside that interval is unused. -/
def θ (m : ℝ) : ℝ := by
  classical
  exact if hm : m ∈ Icc D.mMinus D.mPlus then
    Classical.choose (D.adm.parameter hm).exists else 0

theorem θ_spec (hm : m ∈ Icc D.mMinus D.mPlus) :
    D.θ m ∈ Icc (0:ℝ) 1 ∧ budget D.z D.s D.t g (D.θ m) = m := by
  rw [θ, dite_eq_left hm]
  exact Classical.choose_spec (D.adm.parameter hm).exists

theorem budget_mem (hv : v ∈ Icc (0:ℝ) 1) :
    budget D.z D.s D.t g v ∈ Icc D.mMinus D.mPlus :=
  ⟨D.adm.strictAnti.antitoneOn hv (right_mem_Icc.mpr zero_le_one) hv.2,
    D.adm.strictAnti.antitoneOn (left_mem_Icc.mpr zero_le_one) hv hv.1⟩

theorem θ_budget (hv : v ∈ Icc (0:ℝ) 1) : D.θ (budget D.z D.s D.t g v) = v := by
  obtain ⟨hθ, he⟩ := D.θ_spec (D.budget_mem hv)
  exact D.adm.strictAnti.injOn hθ hv he

def affine (m : ℝ) := -log g + D.α₀ * m + WL g D.α₀ D.p / 2

def fourth (m : ℝ) := mixedRate g (D.θ m) (D.z (g,D.θ m)) (D.r (g,D.θ m))
  (D.s (g,D.θ m)) (D.t (g,D.θ m))

theorem fourth_budget (hv : v ∈ Icc (0:ℝ) 1) :
    D.fourth (budget D.z D.s D.t g v) =
      mixedRate g v (D.z (g,v)) (D.r (g,v)) (D.s (g,v)) (D.t (g,v)) := by
  rw [fourth, D.θ_budget hv]

/-- Sum rate in nats at scaled power m. All formulas agree at the
shared endpoints, as recorded below on closed intervals. -/
def rate (m : ℝ) :=
  if m ≤ D.mL then noise g (m/g^2)
  else if m ≤ D.mS then D.affine m
  else if m ≤ D.mMinus then division (m/g^2)
  else if m ≤ D.mPlus then D.fourth m
  else if m ≤ D.mStar then fifth g (m/g^2)
  else sixth g (m/g^2)

theorem noise_affine : noise g (D.mL/g^2) = D.affine D.mL := by
  have he : g^2 * (D.mL/g^2) = g * D.p := mul_div_cancel₀ _ (pow_ne_zero _ D.pos.ne')
  have hw := StartRates.noise_eq_affine D.pos D.low.private_pos.le he D.α₀
  rw [he] at hw
  exact hw

theorem division_affine : division (D.mS/g^2) = D.affine D.mS := by
  have he : g^2 * (D.mS/g^2) = D.s₀/2 := mul_div_cancel₀ _ (pow_ne_zero _ D.pos.ne')
  have hw := StartRates.division_eq_affine D.pos D.low he
  rw [he] at hw
  exact hw

theorem fourth_left : D.fourth D.mMinus = division (D.mMinus/g^2) := by
  have hv : (1:ℝ) ∈ Icc (0:ℝ) 1 := right_mem_Icc.mpr zero_le_one
  rw [mMinus, D.fourth_budget hv]
  have hs := D.adm.s_pos 1 hv
  have ht := D.adm.t_nonneg 1 hv
  have hg := D.pos
  exact ((D.adm.tie 1 hv).left_join hg D.lt_one hs (by positivity)
    (by unfold Zs; positivity)).1

theorem fourth_right : D.fourth D.mPlus = fifth g (D.mPlus/g^2) := by
  have hv : (0:ℝ) ∈ Icc (0:ℝ) 1 := left_mem_Icc.mpr zero_le_one
  rw [mPlus, D.fourth_budget hv]
  exact ((D.adm.tie 0 hv).right_join D.pos D.lt_one (D.adm.r_pos 0 hv).le
    (D.adm.r_lt 0 hv)).1

theorem fifth_sixth : fifth g (D.mStar/g^2) = sixth g (D.mStar/g^2) := by
  rw [mStar, mul_div_cancel_left₀ _ (pow_ne_zero _ D.pos.ne')]
  exact EndRates.fifth_eq_sixth D.pos D.lt_one

theorem rate_noise (hm : m ≤ D.mL) : D.rate m = noise g (m/g^2) := by
  rw [rate, ite_eq_left hm]

theorem rate_affine (h₁ : D.mL ≤ m) (h₂ : m ≤ D.mS) : D.rate m = D.affine m := by
  rcases h₁.eq_or_lt with he | hl
  · rw [← he, D.rate_noise le_rfl, D.noise_affine]
  rw [rate, ite_eq_right hl.not_ge, ite_eq_left h₂]

theorem rate_division (h₁ : D.mS ≤ m) (h₂ : m ≤ D.mMinus) :
    D.rate m = division (m/g^2) := by
  rcases h₁.eq_or_lt with he | hl
  · rw [← he, D.rate_affine D.mL_lt_mS.le le_rfl, D.division_affine]
  rw [rate, ite_eq_right (D.mL_lt_mS.trans hl).not_ge, ite_eq_right hl.not_ge, ite_eq_left h₂]

theorem rate_fourth (h₁ : D.mMinus ≤ m) (h₂ : m ≤ D.mPlus) :
    D.rate m = D.fourth m := by
  rcases h₁.eq_or_lt with he | hl
  · rw [← he, D.rate_division D.mS_lt_mMinus.le le_rfl, D.fourth_left]
  have hs := D.mS_lt_mMinus.trans hl
  rw [rate, ite_eq_right (D.mL_lt_mS.trans hs).not_ge, ite_eq_right hs.not_ge,
    ite_eq_right hl.not_ge, ite_eq_left h₂]

theorem rate_fifth (h₁ : D.mPlus ≤ m) (h₂ : m ≤ D.mStar) :
    D.rate m = fifth g (m/g^2) := by
  rcases h₁.eq_or_lt with he | hl
  · rw [← he, D.rate_fourth D.mMinus_lt_mPlus.le le_rfl, D.fourth_right]
  have hn := D.mMinus_lt_mPlus.trans hl
  have hs := D.mS_lt_mMinus.trans hn
  rw [rate, ite_eq_right (D.mL_lt_mS.trans hs).not_ge, ite_eq_right hs.not_ge,
    ite_eq_right hn.not_ge, ite_eq_right hl.not_ge, ite_eq_left h₂]

theorem rate_sixth (hm : D.mStar ≤ m) : D.rate m = sixth g (m/g^2) := by
  rcases hm.eq_or_lt with he | hl
  · rw [← he, D.rate_fifth D.mPlus_lt_mStar.le le_rfl, D.fifth_sixth]
  have hp := D.mPlus_lt_mStar.trans hl
  have hn := D.mMinus_lt_mPlus.trans hp
  have hs := D.mS_lt_mMinus.trans hn
  rw [rate, ite_eq_right (D.mL_lt_mS.trans hs).not_ge, ite_eq_right hs.not_ge,
    ite_eq_right hn.not_ge, ite_eq_right hp.not_ge, ite_eq_right hl.not_ge]


theorem division_lt_low (hm : 0 < m) (hS : m < D.mS) :
    division (m/g^2) < D.rate m := by
  have he : g^2 * (m/g^2) = m := mul_div_cancel₀ _ (pow_ne_zero _ D.pos.ne')
  have hp := div_pos hm (sq_pos_of_pos D.pos)
  rcases le_total m D.mL with hL | hL
  · rw [D.rate_noise hL]
    exact StartRates.division_lt_noise D.pos D.low hp (he.trans_le hL)
  · rw [D.rate_affine hL hS.le]
    have h := StartRates.division_lt_affine D.pos D.low hp.le (he.trans_lt hS)
    rw [he] at h
    exact h

theorem division_lt_high (hm : D.mPlus ≤ m) : division (m/g^2) < D.rate m := by
  have hl : 5/2 ≤ m := D.high.trans hm
  rcases le_total m D.mStar with hs | hs
  · rw [D.rate_fifth hm hs]
    exact division_lt_fifth D.pos D.small hl hs
  · rw [D.rate_sixth hs]
    exact division_lt_sixth D.pos (D.small.trans (by norm_num))
      (div_nonneg (by linarith) (sq_nonneg _))

/-- The unique fraction for a middle power gives the three Gaussian
phases, even when one of the shares vanishes. -/
theorem achieves_fourth (ha : a^2 = g) (hb : b^2 = g)
    (hm : g^2 * P ∈ Icc D.mMinus D.mPlus) :
    Achieves a b P (D.fourth (g^2*P)) := by
  obtain ⟨hv, he⟩ := D.θ_spec hm
  obtain ⟨hr, hz, _, _⟩ := D.adm.physical _ hv
  exact MiddleRates.achieve_of_tie ha hb D.pos hv.1 hv.2 hr.le hz.le
    (D.adm.s_pos _ hv).le (D.adm.t_nonneg _ hv) he (D.adm.tie _ hv)

/-- A single plan gives equal rates at every nonnegative physical power. -/
theorem achieves (ha : a^2 = g) (hb : b^2 = g) (hP : 0 ≤ P) :
    Achieves a b P (D.rate (g^2*P)) := by
  have he : g^2 * P / g^2 = P := mul_div_cancel_left₀ _ (pow_ne_zero _ D.pos.ne')
  rcases le_total (g^2 * P) D.mL with hL | hL
  · rw [D.rate_noise hL, he]
    exact StartRates.achieve_noise ha hb hP
  rcases le_total (g^2 * P) D.mS with hS | hS
  · rw [D.rate_affine hL hS]
    exact StartRates.achieve_affine ha hb D.pos D.low.private_pos.le D.low.price hL hS
  rcases le_total (g^2 * P) D.mMinus with hn | hn
  · rw [D.rate_division hS hn, he]
    exact StartRates.achieve_division ha hb hP
  rcases le_total (g^2 * P) D.mPlus with hp | hp
  · rw [D.rate_fourth hn hp]
    exact D.achieves_fourth ha hb ⟨hn, hp⟩
  rcases le_total (g^2 * P) D.mStar with hstar | hstar
  · rw [D.rate_fifth hp hstar, he]
    have hm : 5/2 ≤ g^2*P := D.high.trans hp
    exact EndRates.achieve_fifth ha hb D.pos D.lt_one (by linarith [D.pos])
  · rw [D.rate_sixth hstar, he]
    exact EndRates.achieve_sixth ha hb D.pos D.lt_one
      (le_of_mul_le_mul_left hstar (sq_pos_of_pos D.pos))

theorem le_sumCapacity (ha : a^2 = g) (hb : b^2 = g) (hP : 0 ≤ P) :
    D.rate (g^2*P) ≤ Letters.Operational.sumCapacity a b P P := by
  have h := Letters.Operational.le_sumCapacity a b (D.achieves ha hb hP)
  change D.rate (g^2*P)/2 + D.rate (g^2*P)/2 ≤ _ at h
  rwa [add_halves] at h

theorem achieves_scaled (ha : a^2 = g) (hb : b^2 = g) (hm : 0 ≤ m) :
    Achieves a b (m/g^2) (D.rate m) := by
  have h := D.achieves ha hb (div_nonneg hm (sq_nonneg g))
  rwa [mul_div_cancel₀ _ (pow_ne_zero _ D.pos.ne')] at h

end Plan


/-- The same low family and middle curve work on a whole interval of
positive gains. In particular their asymptotics apply to these plans. -/
theorem eventually_plan_of_family {u p b : ℝ → ℝ} {α h z r s t : Plane → ℝ}
    (L : LowContact.Family u p b) (C : Curve α h z r s t) :
    ∀ᶠ g : ℝ in 𝓝[>] 0, ∃ D : Plan g,
      D.α₀ = u g ∧ D.p = p g ∧ D.s₀ = b g ∧ D.α = α ∧ D.h = h ∧ D.z = z ∧
        D.r = r ∧ D.s = s ∧ D.t = t := by
  have hsmall : ∀ᶠ g : ℝ in 𝓝[>] 0, g < 1/100 :=
    (eventually_lt_nhds (by norm_num : (0:ℝ) < 1/100)).filter_mono nhdsWithin_le_nhds
  have hhigh : ∀ᶠ g : ℝ in 𝓝[>] 0, 5/2 < budget z s t g 0 :=
    (C.right_limit.eventually (eventually_gt_nhds
      (show 5/2 < exp 1 by linarith [exp_one_gt_d9]))).filter_mono nhdsWithin_le_nhds
  filter_upwards [L.contact, C.admissible, C.transitions L, hsmall, hhigh, C.separation]
    with g hL hA horder hg hh hsep
  obtain ⟨_, _, h₁, _, h₂⟩ := horder
  exact ⟨⟨u g, p g, b g, α, h, z, r, s, t, hL, C, hA, h₁, h₂, hg.le, hh.le, hsep⟩,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem eventually_plan : ∀ᶠ g : ℝ in 𝓝[>] 0, Nonempty (Plan g) := by
  obtain ⟨_, _, _, hL⟩ := LowContact.exists_family
  obtain ⟨_, _, _, _, _, _, hC⟩ := exists_curve
  filter_upwards [eventually_plan_of_family hL hC] with g h
  exact ⟨h.choose⟩

/-- At every sufficiently small positive gain, one six-regime rate
function is achievable for all powers and both choices of each sign. -/
theorem all_power :
    ∀ᶠ g : ℝ in 𝓝[>] 0, ∃ D : Plan g, ∀ a b P : ℝ, a^2 = g → b^2 = g → 0 ≤ P →
      Achieves a b P (D.rate (g^2*P)) ∧
      D.rate (g^2*P) ≤ Letters.Operational.sumCapacity a b P P := by
  filter_upwards [eventually_plan] with g h
  obtain ⟨D⟩ := h
  exact ⟨D, fun _ _ _ ha hb hP => ⟨D.achieves ha hb hP, D.le_sumCapacity ha hb hP⟩⟩

end Six
