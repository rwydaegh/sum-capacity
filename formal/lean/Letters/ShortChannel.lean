import Letters.FirstCommon
import Letters.SecondCommon
import Letters.RowExpansion
import Letters.SenderWarming
import Letters.PriceLimit
import Letters.FiniteTest
import Letters.LongChannel

/-! The short-letter estimate on the actual Gaussian channel. The same
orthogonal split is used for the two private rates, both common rates,
and all noise variances. -/

noncomputable section

namespace Letters.Channel

open MeasureTheory Filter Real Comparison Separation Letters.Localization Price Sharp

variable {a b g E ε : ℝ} {k N n : ℕ}

def allowance (g : ℝ) (k : ℕ) (ε : ℝ) :=
  ε / (1 + |remainder g k (Sender.warmFactor g) (Sender.rankFactor g)
    (1000+10*Sender.rankError g)|)

private theorem complement (hn : 0 < n) (s : Finset (Fin n)) :
    ((sᶜ.card : ℝ) / n) ∈ Set.Icc (0:ℝ) 1 ∧
    (s.card : ℝ)/n = 1 - (sᶜ.card : ℝ)/n := by
  have hn' : 0 < (n : ℝ) := by positivity
  have he : (s.card : ℝ) + (sᶜ.card : ℝ) = n := by
    exact_mod_cast (Finset.card_add_card_compl s).trans (Fintype.card_fin n)
  have he' : (s.card : ℝ)/n + (sᶜ.card : ℝ)/n = 1 := by
    rw [← add_div,he,div_self hn'.ne']
  exact ⟨⟨by positivity,by linarith [show 0 ≤ (s.card : ℝ)/n by positivity]⟩,
    eq_sub_of_add_eq he'⟩

private theorem high_state (ha : a^2 = g) (hb : b^2 = g)
    (hg : 1/4 ≤ g) (hg1 : g < 1) (h : Scales g k (allowance g k ε) N)
    (hn : 0 < n) (x y : Input n)
    (hx : (Set.range x.X).Finite) (hy : (Set.range y.X).Finite)
    (hw : (Set.range x.label).Finite) (hv : (Set.range y.label).Finite)
    (hx0 : (∫ w, x.X w ∂x.μ) = 0) (hy0 : (∫ w, y.X w ∂y.μ) = 0)
    (hloss : OutputDivergence.loss a x y (B₁ g (P k N) (Q k N)) +
      OutputDivergence.loss b y x (B₂ g (P k N) (Q k N)) + OutputDivergence.gap g a b x y ≤
        lossCoeff g (η k) * log (P k N) / Q k N)
    (hcov : ‖(P k N)⁻¹ • x.covariance - ContinuousLinearMap.id ℝ (Space n)‖ +
      ‖(Q k N)⁻¹ • y.covariance - ContinuousLinearMap.id ℝ (Space n)‖ ≤ (Q k N/P k N)^8)
    (hs : ShiftEstimate a k N y hy) :
    let r := rows a b x y
    F g (η k) (Q k N) r.S r.T r.D ≤
      Λ g (P k N) (Q k N) x.power y.power - (4*C g/(1+η k)-ε)/P k N := by
  intro r
  let u := x.sender hx hw
  let v := y.sender hy hv
  let e := u.rankBasis g
  let s := u.rankAxes v a g
  let β := (sᶜ.card : ℝ)/n
  let J := fun t => (u.mul (√g)).activeTrace e s t / n
  let J' := fun t => (v.mul (√g)).activeTrace e sᶜ t / n
  let t := (N:ℝ)^6
  have hn' : 0 < (n : ℝ) := by positivity
  have hg₀ : 0 < g := by linarith
  have ht : 1 ≤ t := one_le_two.trans h.ht
  obtain ⟨hβ,he⟩ := complement hn s
  have hgap : u.gap v a b g = OutputDivergence.gap g a b x y :=
    sender_gap g a b x y hx hy hw hv
  obtain ⟨_,h₁,h₂⟩ := u.rank_control v ha hb hg hg1 hn'
  change |u.gain v a b - (s.card:ℝ)/n * L g| ≤ _ at h₁
  rw [he,hgap,show u.gain v a b = _ from sender_gain a b x y hx hy hw hv] at h₁
  rw [hgap,show v.gain u b a = _ from sender_gain b a y x hy hx hv hw] at h₂
  obtain ⟨hS,hT⟩ := RowExpansion.bounds_cov (β := β) x y hn hx0 hy0 ha hb hg hg1
    h.hP h.hQ h.δ_le_one h.invQ (Sender.rankError_pos hg₀ hg1).le hcov
    (hloss.trans h.lossQ) h₁ h₂

  have hJ (z : ℝ) : J z + J' z = u.activePair v a g z := by
    unfold J J'
    rw [← add_div]
    rfl
  have hh : (1-g)*(g*Q k N*J t + g*Q k N*J' t) ≤ g*Q k N *
      ((1+Sender.warmFactor g/√t)*OutputDivergence.gap g a b x y) := by
    rw [← mul_add,hJ,mul_left_comm,← hgap]
    exact mul_le_mul_of_nonneg_left (u.warming v ha hb hg hg1 hn' h.ht) (mul_pos hg₀ h.hQ).le
  have hunit := (hJ 1).trans_le (u.active_unit v ha hb hg hg1 hn')
  rw [hgap] at hunit
  have hfirst := first_common x y hx hy hw hv hn ha hb hg₀ hg1.le h.hQ ht hy0
    ((le_add_of_nonneg_left (norm_nonneg _)).trans hcov) hs e s
  have hsecond := second_common_small x y hx hy hw hv hn ha hb hg₀ hg1.le h.hP h.hQ ht
    hx0 hy0 hcov h.logBound e sᶜ
  dsimp only at hfirst hsecond
  have hcard : n - s.card = sᶜ.card := by simp [Finset.card_compl]
  have hcard' : n - sᶜ.card = s.card := by
    have hu := Finset.card_le_univ s
    rw [Fintype.card_fin] at hu
    omega
  rw [hcard] at hfirst
  rw [hcard',he] at hsecond
  have htail : P k N ^ (-0.15:ℝ) / (n:ℝ) ≤ (Q k N/P k N)^2 :=
    (div_le_self (Real.rpow_nonneg h.hP.le _) (by exact_mod_cast hn)).trans h.power15
  have hD : r.D = u.commonTerm v a b + v.commonTerm u b a := (sender_D a b x y hx hy hw hv).symm
  rw [hD]
  exact priced hg hg1 (Sender.warmFactor_nonneg hg₀ hg1) (Sender.rankFactor_pos hg₀ hg1).le
    h rfl hβ (OutputDivergence.loss_nonneg ..) (OutputDivergence.loss_nonneg ..)
    (OutputDivergence.affine hn x y hx0 hy0 ha hb h.hP.le h.hQ.le)
    hloss hunit hh hS hT (hfirst.trans (add_le_add le_rfl htail)) hsecond


private theorem finite_test (ha : a^2 = g) (hb : b^2 = g)
    (hg : 1/4 ≤ g) (hg1 : g < 1) :
    ShortTest a b g := by
  filter_upwards [eventually_ge_atTop 4194304] with k hk
  intro d _ hd ε hε
  have he : 0 ≤ η k := by unfold η; positivity
  have hE : 0 < allowance g k ε := by unfold allowance; positivity
  filter_upwards [eventually_scales hg hg1 hk hE, high_price_shift hk hd ha hb hg hg1 he]
    with N h hstate
  intro n hn hnd x y hx hy hw hv hx0 hy0 r l hh
  have hΔ := PrivateLabels.gap_nonneg x y ha hb hg hg1.le hn
  obtain ⟨hl,_,hc,hs⟩ := hstate n hn hnd x y hx0 hy0 hy hΔ hh
  exact high_state ha hb hg hg1 h hn x y hx hy hw hv hx0 hy0 hl (hc.trans h.power9) hs


/-- Proposition 6, including every mixture of lengths up to the limit. -/
theorem short_bound (ha : a^2 = g) (hb : b^2 = g)
    (hg : 1/4 ≤ g) (hg1 : g < 1) : ShortEstimate (value (laws a b)) g :=
  short_estimate (by linarith) hg1 (finite_test ha hb hg hg1)

/-- Theorem 1. The inner limit inferior is stated using positive tolerances.
All powers and all distributions are quantified inside this statement. -/
theorem quantitative_gap (ha : a^2 = g) (hb : b^2 = g) (hg : 1/4 ≤ g) (hg1 : g < 1) :
    ∀ᶠ K : ℕ in atTop, ∀ d : ℕ, 0 < d → 128*d ≤ K → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ N : ℕ in atTop, (1-g)^2*(1+g)/(8*g^3*K) - ε ≤
        P K N * (Averaging.H (laws a b N) (P K N) (Q K N) -
          Averaging.H (laws a b d) (P K N) (Q K N)) := by
  have hg₀ : 0 < g := by linarith
  have h := quantitative hg₀ hg1 (long_estimate ha hb hg₀ hg1) (short_bound ha hb hg hg1)
  simp only [gain, div_div] at h
  exact h

/-- At each proposed maximum length, some powers allow a strictly better
rate using a longer letter. The powers may depend on the proposed limit. -/
theorem counterexamples (ha : a^2 = g) (hb : b^2 = g) (hg : 1/4 ≤ g) (hg1 : g < 1)
    (d : ℕ) (hd : 0 < d) :
    ∃ K : ℕ, 128*d ≤ K ∧ ∀ᶠ N in atTop, d < N ∧
      Averaging.H (laws a b d) (P K N) (Q K N) <
      Averaging.H (laws a b N) (P K N) (Q K N) :=
  no_fixed_limit (by linarith) hg1 (long_estimate ha hb (by linarith) hg1)
    (short_bound ha hb hg hg1) d hd

end Letters.Channel
