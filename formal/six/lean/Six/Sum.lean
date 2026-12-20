import Six.JoinsWindow
import Six.PlanSlope
import Six.Budgets
import Six.EulerHigh
import Six.FrameBridge

/-! Composition at one gain and then on a common interval of gains. -/

noncomputable section

namespace Six

open Filter Real Set Letters.Operational
open scoped Topology

variable {g ε a b P Q : ℝ} {D : Plan g}

/-- On the overlap, the high-power bound selects the same expression as
the plan. The last join is stated in physical units in the bound. -/
theorem Plan.high_capacity (D : Plan g) (ha : a^2 = g) (hb : b^2 = g) (hP : 0 ≤ P)
    (hm : D.mPlus ≤ g^2*P)
    (h : sumCapacity a b P P ≤ if P ≤ star g then fifth g P else sixth g P) :
    sumCapacity a b P P = D.rate (g^2*P) := by
  refine le_antisymm (h.trans_eq ?_) (D.le_sumCapacity ha hb hP)
  have he : g^2*P/g^2 = P := mul_div_cancel_left₀ _ (pow_ne_zero _ D.pos.ne')
  split
  · next hstar =>
      rw [D.rate_fifth hm (mul_le_mul_of_nonneg_left hstar (sq_nonneg _)), he]
  · next hstar =>
      rw [D.rate_sixth (mul_le_mul_of_nonneg_left (le_of_not_ge hstar) (sq_nonneg _)), he]

/-- At one gain and one sign pair the equal-power result specifies the
time-division interval for every positive split. -/
theorem Plan.turns (D : Plan g)
    (heq : ∀ p : ℝ, 0 ≤ p → sumCapacity a b p p = D.rate (g^2*p))
    (hP : 0 < P) (hQ : 0 < Q) :
    Budgets.Optimal a b P Q ↔
      D.mS ≤ g^2*(P+Q)/2 ∧ g^2*(P+Q)/2 ≤ D.mMinus := by
  apply Budgets.criterion hP hQ
  intro p hp
  have hh := D.division_eq_rate_iff (mul_pos (sq_pos_of_pos D.pos) hp)
  rw [mul_div_cancel_left₀ _ (pow_ne_zero _ D.pos.ne')] at hh
  rw [heq p hp.le, eq_comm]
  exact hh

/-- Achievability alone rules out time division at every positive
split whose scaled average power lies outside the proposed interval. -/
theorem Plan.turns_necessary (D : Plan g) (ha : a^2 = g) (hb : b^2 = g)
    (hP : 0 < P) (hQ : 0 < Q) (h : Budgets.Optimal a b P Q) :
    D.mS ≤ g^2*(P+Q)/2 ∧ g^2*(P+Q)/2 ≤ D.mMinus := by
  have he := (Budgets.optimal_iff_equal a b hP hQ).mp h
  have hp := half_pos (add_pos hP hQ)
  have hc := (D.le_sumCapacity ha hb hp.le).trans_eq he
  have hh := D.division_lt_rate_iff (mul_pos (sq_pos_of_pos D.pos) hp)
  rw [mul_div_cancel_left₀ _ (pow_ne_zero _ D.pos.ne')] at hh
  have hn := mt hh.mpr (not_lt.mpr hc)
  rw [not_or, not_lt, not_lt, ← mul_div_assoc] at hn
  exact hn

/-- Noisy interference lies on the first branch. -/
theorem Plan.noisy_range (D : Plan g) (hs : 2 ≤ D.s₀) (hP : 0 ≤ P)
    (h : 4*g*(1+g*P)^2 ≤ 1) : g^2*P ≤ D.mL := by
  let q := g*P
  have hg := D.pos
  have hq : 0 ≤ q := mul_nonneg hg.le hP
  have hL : LowContact.den g D.p = D.s₀ + g^2 := by
    rw [D.low.single, sub_add_cancel, LowContact.slope_eq hg D.low.private_pos.le
      D.low.stationary, one_div, inv_inv]
  have hq' : LowContact.den g q ≤ 2 := by
    calc
      _ ≤ g*((1+g)*(1+q))*(1+q) := by
        unfold LowContact.den
        have h₀ : (1+g)*q + g ≤ (1+g)*(1+q) := by linarith
        gcongr
      _ = (1+g)*(g*(1+q)^2) := by ring
      _ ≤ 2*(1/4) := mul_le_mul (by linarith [D.lt_one])
        (by unfold q; linarith only [h]) (by positivity) (by norm_num)
      _ ≤ 2 := by norm_num
  have he := (LowContact.den_strictMono hg).le_iff_le
    (mem_Ici.mpr hq) (mem_Ici.mpr D.low.private_pos.le)
  have hqp : q ≤ D.p := he.mp (by linarith [sq_nonneg g])
  rw [Plan.mL, sq, mul_assoc]
  exact mul_le_mul_of_nonneg_left hqp hg.le

/-- The same plan works for every power, with equality at both ends
of the power axis. The threshold may depend on the specified positive
distance above e. -/
theorem plan_at_ends (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ g : ℝ in 𝓝[>] 0, ∃ D : Plan g,
      (∀ P : ℝ, g^2*P ∈ Ioo D.mMinus D.mPlus → sSup (Separate.rates g P) < D.rate (g^2*P)) ∧
      ∀ a b P : ℝ, a^2 = g → b^2 = g → 0 ≤ P →
      Achieves a b P (D.rate (g^2*P)) ∧
      (4*g*(1+g*P)^2 ≤ 1 ∨ exp 1+ε ≤ g^2*P → sumCapacity a b P P = D.rate (g^2*P)) := by
  obtain ⟨u,p,b,L⟩ := LowContact.exists_family
  obtain ⟨α,h,z,r,s,t,C⟩ := exists_curve
  have hstart := (C.right_limit.eventually
    (eventually_lt_nhds (show exp 1 < exp 1+ε by linarith))).filter_mono
      (nhdsWithin_le_nhds (s := Ioi 0))
  filter_upwards [eventually_plan_of_family L C, Euler.high ε hε, hstart, Separate.eventual_bounds C,
    L.single_limit.eventually (eventually_gt_nhds exp_one_gt_two)] with g hD hhigh h₀ hsep h₁
  obtain ⟨D,_,_,hb₀,hα,hh,hz,hr,hs,ht⟩ := hD
  have htop : D.mPlus ≤ exp 1+ε := by
    rw [Plan.mPlus,hz,hs,ht]
    exact h₀.le
  refine ⟨D,fun _ hp => Separate.strict_loss D ?_ hp,?_⟩
  · rwa [hα,hh,hz,hr]
  intro a b P ha hb hP
  refine ⟨D.achieves ha hb hP,?_⟩
  rintro (hl|hu)
  · have hm := D.noisy_range (by rw [hb₀]; exact h₁.le) hP hl
    rw [D.rate_noise hm, mul_div_cancel_left₀ _ (pow_ne_zero _ D.pos.ne')]
    exact Noisy.capacity ha hb D.pos hP hl
  · exact D.high_capacity ha hb hP (htop.trans hu) (hhigh ha hb hP hu)

theorem capacities_of_estimates (H : Joins.Master) :
    ∀ᶠ g : ℝ in 𝓝[>] 0, ∃ D : Plan g,
      (∀ P : ℝ, g^2*P ∈ Ioo D.mMinus D.mPlus → sSup (Separate.rates g P) < D.rate (g^2*P)) ∧
      ∀ a b P : ℝ, a^2 = g → b^2 = g → 0 ≤ P →
      sumCapacity a b P P = D.rate (g^2*P) := by
  obtain ⟨ε,hε,h⟩ := H.through_fourth
  filter_upwards [h,Euler.high ε hε] with g h₁ h₂
  obtain ⟨D,hstart,_,hsep,hl⟩ := h₁
  refine ⟨D,fun _ hp => Separate.strict_loss D hsep hp,?_⟩
  intro a b P ha hb hP
  rcases le_total (g^2*P) (exp 1+ε) with hlow|hhigh
  · exact hl a b P ha hb hP hlow
  exact D.high_capacity ha hb hP (hstart.trans hhigh) (h₂ ha hb hP hhigh)

/-- Conditional on the separate four-block estimates for capped words,
the same gain threshold and five transitions work for every power
and each of the four possible sign pairs. -/
theorem six_regimes (k : Comparison.Constants)
    (hγ : 2*k.C₁*k.γ ≤ 1/16)
    (hsmall : 2*k.res + 12*k.θ + 2*k.ν < Comparison.η k) {δ : ℝ} (hδ : 0 < δ)
    (hin : ∀ᶠ g in 𝓝[>] (0:ℝ), Comparison.Inputs k δ g) :
    ∃ g₀ : ℝ, 0 < g₀ ∧ ∀ g : ℝ, 0 < g → g < g₀ → ∃ D : Plan g,
      (0 < D.mL ∧ D.mL < D.mS ∧ D.mS < D.mMinus ∧ D.mMinus < D.mPlus ∧
        D.mPlus < g^2*star g) ∧
      (∀ P : ℝ, g^2*P ∈ Ioo D.mMinus D.mPlus → sSup (Separate.rates g P) < D.rate (g^2*P)) ∧
      ∀ a b : ℝ, a^2 = g → b^2 = g →
        (∀ P : ℝ, 0 ≤ P → Achieves a b P (D.rate (g^2*P)) ∧
          sumCapacity a b P P = D.rate (g^2*P)) ∧
        (∀ P Q : ℝ, 0 < P → 0 < Q → (Budgets.Optimal a b P Q ↔
          D.mS ≤ g^2*(P+Q)/2 ∧ g^2*(P+Q)/2 ≤ D.mMinus)) := by
  have H := Comparison.joins_master k hγ hsmall hδ hin
  obtain ⟨g₀,h₀,h⟩ :=
    mem_nhdsGT_iff_exists_Ioo_subset.mp (capacities_of_estimates H)
  refine ⟨g₀,h₀,?_⟩
  intro g hg hg'
  obtain ⟨D,hsep,hD⟩ := h (show g ∈ Ioo 0 g₀ from ⟨hg,hg'⟩)
  refine ⟨D,D.transitions,hsep,?_⟩
  intro a b ha hb
  exact ⟨fun P hp => ⟨D.achieves ha hb hp,hD a b P ha hb hp⟩,
    fun _ _ hp hq => D.turns (fun p h => hD a b p ha hb h) hp hq⟩

/-- On the covariance decomposition of the actual words, it suffices to
supply the pilot observations and the separate information, transport
and path estimates. -/
theorem six_regimes_of_frames (k : Comparison.Constants)
    (b : Comparison.Heats) (m : Comparison.TwoRows.Smoothing k b)
    (hγ : 2*k.C₁*k.γ ≤ 1/16)
    (hsmall : 2*k.res + 12*k.θ + 2*k.ν < Comparison.η k)
    (hr : 3/b.ξ*k.res ≤ k.ν/3) {δ : ℝ} (hδ : 0 < δ)
    (hd : δ ≤ 1/100) (hin : ∀ᶠ g in 𝓝[>] (0:ℝ), FrameBridge.Hypotheses k b m δ g) :
    ∃ g₀ : ℝ, 0 < g₀ ∧ ∀ g : ℝ, 0 < g → g < g₀ → ∃ D : Plan g,
      (0 < D.mL ∧ D.mL < D.mS ∧ D.mS < D.mMinus ∧ D.mMinus < D.mPlus ∧
        D.mPlus < g^2*star g) ∧
      (∀ P : ℝ, g^2*P ∈ Ioo D.mMinus D.mPlus → sSup (Separate.rates g P) < D.rate (g^2*P)) ∧
      ∀ a b : ℝ, a^2 = g → b^2 = g →
        (∀ P : ℝ, 0 ≤ P → Achieves a b P (D.rate (g^2*P)) ∧
          sumCapacity a b P P = D.rate (g^2*P)) ∧
        (∀ P Q : ℝ, 0 < P → 0 < Q → (Budgets.Optimal a b P Q ↔
          D.mS ≤ g^2*(P+Q)/2 ∧ g^2*(P+Q)/2 ≤ D.mMinus)) := by
  have hi := FrameBridge.components k b m hd hin
  obtain ⟨d,hd',h⟩ := Comparison.TwoRows.inputs k b m hr hδ hi
  exact six_regimes k hγ hsmall hd' h

end Six

