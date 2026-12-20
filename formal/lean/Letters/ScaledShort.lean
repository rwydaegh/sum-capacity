import Letters.ShortChannel
import Letters.ScaledPrice
import Letters.ScaledClipping
import Letters.ScaledCommon
import Letters.ScaledSecond

/-! Scale both budget powers by one real factor. All input laws, all lengths
up to d, and all factors in [1,2] share a single threshold in N. The clipping
error is still evaluated at the unscaled larger power. -/
noncomputable section

namespace Letters.Channel

open MeasureTheory Filter Real Comparison Separation Letters.Localization Price Sharp

variable {a b g l ε : ℝ} {k N n : ℕ}

private theorem scaled_complement (hn : 0 < n) (s : Finset (Fin n)) :
    ((sᶜ.card : ℝ) / n) ∈ Set.Icc (0:ℝ) 1 ∧
    (s.card : ℝ)/n = 1 - (sᶜ.card : ℝ)/n := by
  have hn' : 0 < (n : ℝ) := by positivity
  have he : (s.card : ℝ) + (sᶜ.card : ℝ) = n := by
    exact_mod_cast (Finset.card_add_card_compl s).trans (Fintype.card_fin n)
  have he' : (s.card : ℝ)/n + (sᶜ.card : ℝ)/n = 1 := by
    rw [← add_div,he,div_self hn'.ne']
  exact ⟨⟨by positivity,by linarith [show 0 ≤ (s.card : ℝ)/n by positivity]⟩,
    eq_sub_of_add_eq he'⟩

private theorem scaled_high_state (ha : a^2 = g) (hb : b^2 = g)
    (hg : 1/4 ≤ g) (hg1 : g < 1) (hl : 1 ≤ l) (hl' : l ≤ 2)
    (h : ScaledScales g k (allowance g k ε) N l)
    (hn : 0 < n) (x y : Input n)
    (hx : (Set.range x.X).Finite) (hy : (Set.range y.X).Finite)
    (hw : (Set.range x.label).Finite) (hv : (Set.range y.label).Finite)
    (hx0 : (∫ w, x.X w ∂x.μ) = 0) (hy0 : (∫ w, y.X w ∂y.μ) = 0)
    (hloss : OutputDivergence.loss a x y (B₁ g (l * P k N) (l * Q k N)) +
      OutputDivergence.loss b y x (B₂ g (l * P k N) (l * Q k N)) + OutputDivergence.gap g a b x y ≤
        lossCoeff g (η k) * log (l * P k N) / (l * Q k N))
    (hcov : ‖(l * P k N)⁻¹ • x.covariance - ContinuousLinearMap.id ℝ (Space n)‖ +
      ‖(l * Q k N)⁻¹ • y.covariance - ContinuousLinearMap.id ℝ (Space n)‖ ≤ ((l * Q k N)/(l * P k N))^8)
    (hs : ScaledShiftEstimate a l k N (y.sender hy hv)) :
    let r := rows a b x y
    F g (η k) (l * Q k N) r.S r.T r.D ≤
      Λ g (l * P k N) (l * Q k N) x.power y.power - (4*C g/(1+η k)-ε)/(l * P k N) := by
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
  obtain ⟨hβ,he⟩ := scaled_complement hn s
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
  have hh : (1-g)*(g*(l * Q k N)*J t + g*(l * Q k N)*J' t) ≤ g*(l * Q k N) *
      ((1+Sender.warmFactor g/√t)*OutputDivergence.gap g a b x y) := by
    rw [← mul_add,hJ,mul_left_comm,← hgap]
    exact mul_le_mul_of_nonneg_left (u.warming v ha hb hg hg1 hn' h.ht) (mul_pos hg₀ h.hQ).le
  have hunit := (hJ 1).trans_le (u.active_unit v ha hb hg hg1 hn')
  rw [hgap] at hunit
  have hfirst := scaled_first_common x y hx hy hw hv hn ha hb hg₀ hg1.le h.hQ hl (hl'.trans h.ht) hy0
    ((le_add_of_nonneg_left (norm_nonneg _)).trans hcov) hs e s
  have hsecond := scaled_second_common_small x y hx hy hw hv hn ha hb hg₀ hg1.le h.hP h.hQ ht
    hx0 hy0 hcov h.logBound e sᶜ
  dsimp only at hfirst hsecond
  have hcard : n - s.card = sᶜ.card := by simp [Finset.card_compl]
  have hcard' : n - sᶜ.card = s.card := by
    have hu := Finset.card_le_univ s
    rw [Fintype.card_fin] at hu
    omega
  rw [hcard] at hfirst
  rw [hcard',he] at hsecond
  have htail : P k N ^ (-0.15:ℝ) / (n:ℝ) ≤ ((l * Q k N)/(l * P k N))^2 :=
    (div_le_self (Real.rpow_nonneg h.hPbase.le _) (by exact_mod_cast hn)).trans h.power15
  have hD : r.D = u.commonTerm v a b + v.commonTerm u b a := (sender_D a b x y hx hy hw hv).symm
  rw [hD]
  exact scaled_priced hg hg1 (Sender.warmFactor_nonneg hg₀ hg1) (Sender.rankFactor_pos hg₀ hg1).le
    h rfl hβ (OutputDivergence.loss_nonneg ..) (OutputDivergence.loss_nonneg ..)
    (OutputDivergence.affine hn x y hx0 hy0 ha hb h.hP.le h.hQ.le)
    hloss hunit hh hS hT (hfirst.trans (add_le_add le_rfl htail)) hsecond

private theorem scaled_loss_bound {p q : ℝ} {d : ℕ}
    (hg : 0 < g) (hg1 : g < 1) (he : 0 ≤ η k)
    (hp : 0 < p) (hq : |γ g (η k)| + m g (η k) < q)
    (hd : 0 < d) (hε : 0 < ε)
    (h : FiniteTest a b g (η k) p q ((4*C g/(1+η k) - 4*ε)/p) d) :
    C g/(1+η k) - ε ≤ p * (Comparison.ref g p q - Averaging.H (laws a b d) p q) := by
  have hc := C_pos hg hg1
  have hu : 4*C g/(1+η k) ≤ 4*C g :=
    div_le_self (by positivity) (by linarith)
  have hc' : (4*C g/(1+η k) - 4*ε)/p ≤ 5*C g/p :=
    div_le_div_of_nonneg_right (by linarith) hp.le
  have hbound := finite_test_bound hg hg1 he hp hq hd hc' h
  have hmul := mul_le_mul_of_nonneg_left (sub_le_sub_left hbound (Comparison.ref g p q)) hp.le
  rw [sub_sub_cancel, ← mul_div_assoc, mul_div_cancel₀ _ hp.ne', mul_div_assoc 4 (C g)] at hmul
  linarith only [hmul]

/-- A common threshold for the row weights suffices after scaling,
since every admissible multiplier increases the smaller power. -/
private theorem scaled_weights (hg : 0 < g) (hg1 : g < 1) (hk : 4194304 ≤ k) :
    ∀ᶠ N in atTop, ∀ l : ℝ, 1 ≤ l → |γ g (η k)| + m g (η k) < l * Q k N := by
  have hq : Tendsto (Q k) atTop atTop :=
    (tendsto_pow_atTop (by omega : k - 1 ≠ 0)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
  have hη : 0 ≤ η k := by unfold η; positivity
  filter_upwards [hq.eventually (eventually_gt_atTop (|γ g (η k)| + m g (η k)))] with N hN
  intro l hl
  have hp := (add_pos_of_nonneg_of_pos (abs_nonneg _) (m_pos hg hg1 hη)).trans hN
  exact hN.trans_le (le_mul_of_one_le_left hp.le hl)

/-- The short-letter loss at any pair of powers on the indicated segment.
The repetition threshold may depend on the exponent, length limit and
tolerance, and is uniform in the multiplier and the channel inputs. -/
theorem scaled_short_bound (ha : a^2 = g) (hb : b^2 = g)
    (hg : 1/4 ≤ g) (hg1 : g < 1) :
    ∀ᶠ k : ℕ in atTop, ∀ d : ℕ, 0 < d → 128*d ≤ k → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ N : ℕ in atTop, ∀ l ∈ Set.Icc (1 : ℝ) 2,
        C g/(1+η k) - ε ≤ (l * P k N) * (Comparison.ref g (l * P k N) (l * Q k N) -
          Averaging.H (laws a b d) (l * P k N) (l * Q k N)) := by
  have hg₀ : 0 < g := by linarith
  filter_upwards [eventually_ge_atTop 4194304] with k hk
  intro d hd hdk ε hε
  have he : 0 ≤ η k := by unfold η; positivity
  have hE : 0 < allowance g k (4*ε) := by unfold allowance; positivity
  filter_upwards [eventually_scaled_scales hg hg1 hk hE, scaled_weights hg₀ hg1 hk,
    scaled_high_price_shift hk hdk ha hb hg hg1 he] with N h hq hstate
  intro l hl
  have hS := h l hl.1 hl.2
  refine scaled_loss_bound hg₀ hg1 he hS.hP (hq l hl.1) hd hε ?_
  intro n hn hnd x y hx hy hw hv hx0 hy0 r t hh
  have hΔ := PrivateLabels.gap_nonneg x y ha hb hg hg1.le hn
  obtain ⟨hloss, _, hc, hs⟩ :=
    hstate l hl.1 hl.2 n hn hnd x y hx0 hy0 hy hv hΔ hh
  exact scaled_high_state ha hb hg hg1 hl.1 hl.2 hS hn x y hx hy hw hv hx0 hy0
    hloss (hc.trans hS.power9) hs

end Letters.Channel
