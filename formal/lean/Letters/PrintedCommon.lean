import Letters.PrintedScales
import Letters.SecondCommon
import Letters.RowExpansion
import Letters.SenderWarming
import Letters.FiniteTest

/-! Common information at the smoothing time used in Lemma 7. The
localization bound alone suffices on centered finite letters. The
covariance and shift estimates are derived uniformly before choosing
the active axes. All errors are in doubled units per channel use. -/

noncomputable section

namespace Letters.Channel.Printed

open MeasureTheory ProbabilityTheory InformationTheory Real Filter
open Comparison Separation Price Sharp Letters.Localization OutputDivergence
open scoped ENNReal Topology

variable {a b g M : ℝ} {k N n : ℕ}

/-- The sum of both output losses and the private gap from the
localization estimate, with an arbitrary fixed constant M. -/
def Localized (a b g M : ℝ) (k N : ℕ) (x y : Input n) : Prop :=
  loss a x y (B₁ g (P k N) (Q k N)) + loss b y x (B₂ g (P k N) (Q k N)) +
    gap g a b x y ≤ M * log (P k N) / Q k N

private theorem kl_le {D : ℝ≥0∞} {R : ℝ} (hd : D ≠ ∞) (h : 2 * D.toReal ≤ R) :
    D ≤ ENNReal.ofReal R :=
  (ENNReal.ofReal_toReal hd).symm.trans_le (ENNReal.ofReal_le_ofReal
    (by linarith only [h, ENNReal.toReal_nonneg (a := D)]))

private theorem from_localization (ha : a ^ 2 = g) (hb : b ^ 2 = g)
    (hg : 1 / 4 ≤ g) (hg1 : g < 1) (h : Bounds g M k N)
    (hn : 0 < n) (hnk : n ≤ k) (x y : Input n)
    (hx : (∫ w, x.X w ∂x.μ) = 0) (hy : (∫ w, y.X w ∂y.μ) = 0)
    (hl : Localized a b g M k N x y) :
    loss a x y (B₁ g (P k N) (Q k N)) + loss b y x (B₂ g (P k N) (Q k N)) +
        gap g a b x y ≤ ratio k N ^ 8 ∧
    heat k N * gap g a b x y ≤ ratio k N ^ 2 ∧
    OutputBounds a b (P k N) (Q k N) x y ∧
    ‖(P k N)⁻¹ • x.covariance - ContinuousLinearMap.id ℝ (Space n)‖ +
      ‖(Q k N)⁻¹ • y.covariance - ContinuousLinearMap.id ℝ (Space n)‖ ≤ ratio k N ^ 8 := by
  have hg0 : 0 < g := by linarith
  have hP := h.hP
  have hQ := h.large.qpos
  have h₁ : 0 < B₁ g (P k N) (Q k N) := by unfold B₁; positivity
  have h₂ : 0 < B₂ g (P k N) (Q k N) := by unfold B₂; positivity
  let e := loss a x y (B₁ g (P k N) (Q k N))
  let f := loss b y x (B₂ g (P k N) (Q k N))
  have he : 0 ≤ e := loss_nonneg ..
  have hf : 0 ≤ f := loss_nonneg ..
  have hδ := PrivateLabels.gap_nonneg x y ha hb hg hg1.le hn
  change e + f + gap g a b x y ≤ _ at hl
  have hs := h.localized hl (add_nonneg (add_nonneg he hf) hδ) hnk
  have hne : (n : ℝ) * e ≤ N / Q k N :=
    (mul_le_mul_of_nonneg_left (by linarith only [hf, hδ] : e ≤ e + f + gap g a b x y)
      (Nat.cast_nonneg n)).trans hs
  have hnf : (n : ℝ) * f ≤ N / Q k N :=
    (mul_le_mul_of_nonneg_left (by linarith only [he, hδ] : f ≤ e + f + gap g a b x y)
      (Nat.cast_nonneg n)).trans hs
  have hsmall : (N : ℝ) / Q k N ≤ 1 :=
    h.divergence.trans (rpow_le_one_of_one_le_of_nonpos h.large.pone (by norm_num))
  have o := outputs hn ha hb hP hQ x y hx hy
  have hcov := covariance_bound hg0 hg1 h.large (o.projections hg0 hP hQ) hne hnf hsmall
  have hk := hn.trans_le hnk
  refine ⟨(h.loss_bounds hl (add_nonneg (add_nonneg he hf) hδ) hk).1,
    (h.loss_bounds (le_trans (le_add_of_nonneg_left (add_nonneg he hf)) hl) hδ hk).2,
    ⟨?_, ?_⟩, hcov.trans (h.covariance.trans h.power9)⟩
  · have hu := hne.trans h.divergence
    unfold e at hu
    rw [o.loss₁, normalized_kl a x y h₁] at hu
    have ht := o.finite₁
    rw [normalized_kl a x y h₁] at ht
    rw [ha]
    exact kl_le ht hu
  · have hu := hnf.trans h.divergence
    unfold f at hu
    rw [o.loss₂, normalized_kl b y x h₂] at hu
    have ht := o.finite₂
    rw [normalized_kl b y x h₂] at ht
    rw [hb, show 1 + Q k N + g * P k N = B₂ g (P k N) (Q k N) by unfold B₂; ring]
    exact kl_le ht hu


/-- The second active rank fraction. The first is its complement. -/
def beta₂ (u v : Sender n) (a g : ℝ) :=
  ((u.rankAxes v a g)ᶜ.card : ℝ) / n

/-- Heated Fisher traces on the two complementary sets of axes. -/
def ell₁ (u v : Sender n) (a g : ℝ) (k N : ℕ) :=
  g * Q k N * ((u.mul (√g)).activeTrace (u.rankBasis g) (u.rankAxes v a g) (heat k N) / n)

def ell₂ (u v : Sender n) (a g : ℝ) (k N : ℕ) :=
  g * Q k N * ((v.mul (√g)).activeTrace (u.rankBasis g) (u.rankAxes v a g)ᶜ (heat k N) / n)

def rowError (g : ℝ) := 1000 + 10 * Sender.rankError g

def commonError (g : ℝ) := rowError g + Sender.rankFactor g + 34

/-- The common-information estimate and the two private bounds used with it.
The same pair of projections and the same heating variance enter all three. -/
structure Estimates (a b g : ℝ) (k N : ℕ) (x y : Input n)
    (hx : x.FiniteAlphabet) (hy : y.FiniteAlphabet) : Prop where
  common :
    let u := x.sender hx.1 hx.2
    let v := y.sender hy.1 hy.2
    let r := rows a b x y
    r.D - r.S ≤ g * (1 + η k) * (ell₁ u v a g k N + ell₂ u v a g k N) -
      (1 + L g) * beta₂ u v a g - g * ratio k N + commonError g * ratio k N ^ 2
  cost :
    let u := x.sender hx.1 hx.2
    let v := y.sender hy.1 hy.2
    A g * (ell₁ u v a g k N + ell₂ u v a g k N) - Sender.warmFactor g * ratio k N ^ 2 ≤
      Q k N * gap g a b x y
  difference :
    let u := x.sender hx.1 hx.2
    let v := y.sender hy.1 hy.2
    let r := rows a b x y
    (g⁻¹ - g) * ratio k N - 2 * L g * beta₂ u v a g - rowError g * ratio k N ^ 2 ≤ r.T - r.S

private theorem combine (hg : 1 / 4 ≤ g) (hg1 : g < 1) (h : Bounds g M k N)
    {S D₁ D₂ Δ ℓ₁ ℓ₂ J J' β : ℝ}
    (hβ : β ∈ Set.Icc (0:ℝ) 1) (hΔ : 0 ≤ Δ)
    (hJ : J + J' ≤ Sender.rankFactor g * Δ)
    (hheat : heat k N * Δ ≤ ratio k N ^ 2)
    (hS : log (P k N) + g * ratio k N + β * L g - rowError g * ratio k N ^ 2 ≤ S)
    (h₁ : D₁ ≤ L g + β * log (g ^ 2 * Q k N) + (heat k N - 1) * J +
      β * (ratio k N ^ 8 + 2 * heat k N / (g ^ 2 * Q k N)) +
      g * (1 + η k) * ℓ₁ + ratio k N ^ 2)
    (h₂ : D₂ ≤ L g + (1 - β) * log (g ^ 2 * P k N) + (heat k N - 1) * J' +
      (1 - β) * (ratio k N ^ 8 + 2 * heat k N / (g ^ 2 * P k N)) +
      β * (log (P k N / Q k N) - 1) + g * (1 + η k) * ℓ₂) :
    D₁ + D₂ - S ≤ g * (1 + η k) * (ℓ₁ + ℓ₂) - (1 + L g) * β - g * ratio k N +
      commonError g * ratio k N ^ 2 := by
  have hg0 : 0 < g := by linarith
  have hR := (Sender.rankFactor_pos hg0 hg1).le
  have ht : 1 ≤ heat k N := one_le_two.trans h.ht
  have htime : (heat k N - 1) * J + (heat k N - 1) * J' ≤
      Sender.rankFactor g * ratio k N ^ 2 := by
    linarith only [mul_le_mul_of_nonneg_left hJ (sub_nonneg.mpr ht),
      mul_le_mul_of_nonneg_left hheat hR, mul_nonneg hR hΔ]
  obtain ⟨hl, hr⟩ := h.inactive_costs hg
  have hlog : L g + β * log (g ^ 2 * Q k N) + L g + (1 - β) * log (g ^ 2 * P k N) +
      β * (log (P k N / Q k N) - 1) = log (P k N) - β := by
    rw [L, log_mul (by positivity) h.large.qpos.ne', log_mul (by positivity) h.hP.ne',
      log_div h.hP.ne' h.large.qpos.ne', log_pow]
    push_cast
    ring
  unfold commonError
  linarith only [h₁, h₂, hS, htime, hlog, mul_le_mul_of_nonneg_left hl hβ.1,
    mul_le_mul_of_nonneg_left hr (sub_nonneg.mpr hβ.2)]

private theorem cost (hg : 0 < g) (hg1 : g < 1) (h : Bounds g M k N)
    {ℓ₁ ℓ₂ Δ : ℝ} (hloss : Δ ≤ M * log (P k N) / Q k N)
    (hwarm : (1 - g) * (ℓ₁ + ℓ₂) ≤
      g * Q k N * ((1 + Sender.warmFactor g / √(heat k N)) * Δ)) :
    A g * (ℓ₁ + ℓ₂) - Sender.warmFactor g * ratio k N ^ 2 ≤ Q k N * Δ := by
  have hu : Q k N * Δ ≤ M * log (P k N) := by
    rw [mul_comm]
    exact (le_div_iff₀ h.large.qpos).mp hloss
  have hi := mul_le_mul_of_nonneg_left
    ((div_le_div_of_nonneg_right hu (sqrt_nonneg _)).trans h.warm)
    (Sender.warmFactor_nonneg hg hg1)
  have hw := (mul_le_mul_iff_right₀ hg).mp (show
      g * (A g * (ℓ₁ + ℓ₂)) ≤ g * (Q k N * ((1 + Sender.warmFactor g / √(heat k N)) * Δ)) by
    rw [← mul_assoc g, show g * A g = 1 - g by unfold A; field_simp, ← mul_assoc]
    exact hwarm)
  linear_combination hi + hw

/-- Simultaneous estimates on every localized finite state. In particular,
the threshold in N does not depend on either input or the dimension. -/
theorem estimates (hk : 4194304 ≤ k) (ha : a ^ 2 = g) (hb : b ^ 2 = g)
    (hg : 1 / 4 ≤ g) (hg1 : g < 1) (M : ℝ) :
    ∀ᶠ N in atTop, ∀ n : ℕ, 0 < n → 128 * n ≤ k → ∀ x y : Input n,
      ∀ hx : x.FiniteAlphabet, ∀ hy : y.FiniteAlphabet,
      (∫ w, x.X w ∂x.μ) = 0 → (∫ w, y.X w ∂y.μ) = 0 →
      Localized a b g M k N x y → Estimates a b g k N x y hx hy := by
  have hs := eventually_all.mpr fun i : Fin (k / 128 + 1) =>
    shift_from_channel (n := i.val) hk (by omega) (hg.trans_eq ha.symm)
      (ha.trans_lt hg1) (hb.trans_lt hg1)
  filter_upwards [hs, eventually_bounds hg hg1 hk M] with N hshift h
  intro n hn hnk x y hx hy hx0 hy0 hl
  obtain ⟨hl8, htime, ho, hc⟩ :=
    from_localization ha hb hg hg1 h hn (by omega) x y hx0 hy0 hl
  have hsh := hshift ⟨n, by omega⟩ x y hx0 hy0 hy.1 ho
  let u := x.sender hx.1 hx.2
  let v := y.sender hy.1 hy.2
  let e := u.rankBasis g
  let s := u.rankAxes v a g
  let β := (sᶜ.card : ℝ) / n
  let J := fun t => (u.mul (√g)).activeTrace e s t / n
  let J' := fun t => (v.mul (√g)).activeTrace e sᶜ t / n
  have hn' : 0 < (n : ℝ) := by positivity
  have hg0 : 0 < g := by linarith
  have ht : 1 ≤ heat k N := one_le_two.trans h.ht
  have hcard : s.card + sᶜ.card = n := (Finset.card_add_card_compl s).trans (Fintype.card_fin n)
  have he : (s.card : ℝ) / n = 1 - β := by
    apply eq_sub_of_add_eq
    unfold β
    rw [← add_div, ← Nat.cast_add, hcard, div_self hn'.ne']
  have hβ : β ∈ Set.Icc (0:ℝ) 1 :=
    ⟨by unfold β; positivity, by linarith only [he, show 0 ≤ (s.card : ℝ) / n by positivity]⟩
  have hgap : u.gap v a b g = gap g a b x y :=
    sender_gap g a b x y hx.1 hy.1 hx.2 hy.2
  obtain ⟨_, h₁, h₂⟩ := u.rank_control v ha hb hg hg1 hn'
  change |u.gain v a b - (s.card : ℝ) / n * L g| ≤ _ at h₁
  rw [he, hgap, show u.gain v a b = _ from sender_gain a b x y hx.1 hy.1 hx.2 hy.2] at h₁
  rw [hgap, show v.gain u b a = _ from sender_gain b a y x hy.1 hx.1 hy.2 hx.2] at h₂
  obtain ⟨hS, hT⟩ := RowExpansion.bounds_cov (β := β) x y hn hx0 hy0 ha hb hg hg1
    h.hP h.large.qpos h.δle h.invQ (Sender.rankError_pos hg0 hg1).le hc hl8 h₁ h₂
  have hJ (z : ℝ) : J z + J' z = u.activePair v a g z := by
    unfold J J'
    rw [← add_div]
    rfl
  refine ⟨?_, ?_, hT⟩
  · have hunit := (hJ 1).trans_le (u.active_unit v ha hb hg hg1 hn')
    rw [hgap] at hunit
    have hfirst := first_common x y hx.1 hy.1 hx.2 hy.2 hn ha hb hg0 hg1.le h.large.qpos ht hy0
      ((le_add_of_nonneg_left (norm_nonneg _)).trans hc) hsh e s
    have hsecond := second_common_small x y hx.1 hy.1 hx.2 hy.2 hn ha hb hg0 hg1.le
      h.hP h.large.qpos ht hx0 hy0 hc h.logBound e sᶜ
    dsimp only at hfirst hsecond
    rw [show n - s.card = sᶜ.card by omega] at hfirst
    rw [show n - sᶜ.card = s.card by omega, he] at hsecond
    have htail : P k N ^ (-0.15:ℝ) / (n:ℝ) ≤ ratio k N ^ 2 :=
      (div_le_self (Real.rpow_nonneg h.hP.le _) (by exact_mod_cast hn)).trans h.power15
    dsimp only
    rw [← sender_D a b x y hx.1 hy.1 hx.2 hy.2]
    exact combine (ℓ₁ := ell₁ u v a g k N) (ℓ₂ := ell₂ u v a g k N)
      hg hg1 h hβ (PrivateLabels.gap_nonneg x y ha hb hg hg1.le hn) hunit htime hS
      (hfirst.trans (add_le_add le_rfl htail)) hsecond
  · have hl' : gap g a b x y ≤ M * log (P k N) / Q k N :=
      (le_add_of_nonneg_left (add_nonneg (loss_nonneg ..) (loss_nonneg ..))).trans hl
    apply cost hg0 hg1 h hl'
    change (1 - g) * (g * Q k N * J (heat k N) + g * Q k N * J' (heat k N)) ≤ _
    rw [← mul_add, hJ, mul_left_comm, ← hgap]
    exact mul_le_mul_of_nonneg_left (u.warming v ha hb hg hg1 hn' h.ht)
      (mul_pos hg0 h.large.qpos).le

/-- Lemma 7. The error coefficient depends only on g, even if the
threshold for N also depends on the localization constant and k. -/
theorem common (hk : 4194304 ≤ k) (ha : a ^ 2 = g) (hb : b ^ 2 = g)
    (hg : 1 / 4 ≤ g) (hg1 : g < 1) (M : ℝ) :
    ∀ᶠ N in atTop, ∀ n : ℕ, 0 < n → 128 * n ≤ k → ∀ x y : Input n,
      ∀ hx : x.FiniteAlphabet, ∀ hy : y.FiniteAlphabet,
      (∫ w, x.X w ∂x.μ) = 0 → (∫ w, y.X w ∂y.μ) = 0 →
      Localized a b g M k N x y →
        let u := x.sender hx.1 hx.2
        let v := y.sender hy.1 hy.2
        let r := rows a b x y
        r.D - r.S ≤ g * (1 + η k) * (ell₁ u v a g k N + ell₂ u v a g k N) -
          (1 + L g) * beta₂ u v a g - g * ratio k N + commonError g * ratio k N ^ 2 := by
  filter_upwards [estimates hk ha hb hg hg1 M] with N h
  intro n hn hnk x y hx hy hx0 hy0 hl
  exact (h n hn hnk x y hx hy hx0 hy0 hl).common

/-- The state price threshold implies the localization hypothesis. -/
theorem high_price (hk : 4194304 ≤ k) (ha : a ^ 2 = g) (hb : b ^ 2 = g)
    (hg : 1 / 4 ≤ g) (hg1 : g < 1) :
    ∀ᶠ N in atTop, ∀ n : ℕ, 0 < n → 128 * n ≤ k → ∀ x y : Input n,
      ∀ hx : x.FiniteAlphabet, ∀ hy : y.FiniteAlphabet,
      (∫ w, x.X w ∂x.μ) = 0 → (∫ w, y.X w ∂y.μ) = 0 →
      let r := rows a b x y
      Λ g (P k N) (Q k N) x.power y.power - 5 * C g / P k N ≤ F g (η k) (Q k N) r.S r.T r.D →
        Estimates a b g k N x y hx hy := by
  have hg0 : 0 < g := by linarith
  have he : 0 ≤ η k := by unfold η; positivity
  filter_upwards [estimates hk ha hb hg hg1 (lossCoeff g (η k)),
    eventually_regime (g := g) (η k) (show 60 ≤ k by omega)] with N h hr
  intro n hn hnk x y hx hy hx0 hy0 r hh
  exact h n hn hnk x y hx hy hx0 hy0
    (localize hn (by omega) ha hb hg0 hg1 he hr x y hx0 hy0
      (PrivateLabels.gap_nonneg x y ha hb hg hg1.le hn) hh).1

private theorem small (hg : 1 / 4 ≤ g) (hg1 : g < 1) (hk : 4194304 ≤ k)
    (R : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N in atTop, 0 < P k N ∧ 0 < Q k N ∧ R * ratio k N ^ 2 ≤ ε * ratio k N := by
  filter_upwards [eventually_scales hg hg1 hk
    (show 0 < ε / (1 + |R|) by positivity)] with N h
  have hu := (le_div_iff₀ (by positivity : 0 < 1 + |R|)).mp h.small
  have hv : R * ratio k N ≤ ε := by
    unfold ratio
    linarith only [hu, h.hδ, mul_le_mul_of_nonneg_right (le_abs_self R) h.hδ.le]
  refine ⟨h.hP, h.hQ, ?_⟩
  rw [sq, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hv h.hδ.le

/-- In particular, the displayed remainder in Lemma 7 is uniformly o(δ). -/
theorem common_error (hg : 1 / 4 ≤ g) (hg1 : g < 1) (hk : 4194304 ≤ k)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N in atTop, |commonError g * ratio k N ^ 2| ≤ ε * ratio k N := by
  filter_upwards [small hg hg1 hk |commonError g| hε] with N h
  rw [abs_mul, abs_of_nonneg (sq_nonneg (ratio k N))]
  exact h.2.2

/-- Proposition 6 obtained from the printed variance P^0.04. -/
theorem short_bound (ha : a ^ 2 = g) (hb : b ^ 2 = g)
    (hg : 1 / 4 ≤ g) (hg1 : g < 1) : ShortEstimate (value (laws a b)) g := by
  have hg0 : 0 < g := by linarith
  apply short_estimate hg0 hg1
  filter_upwards [eventually_ge_atTop 4194304] with k hk
  intro d _ hd ε hε
  have he : 0 ≤ η k := by unfold η; positivity
  let R := Sender.warmFactor g - γ g (η k) * rowError g + m g (η k) * commonError g
  filter_upwards [high_price hk ha hb hg hg1, small hg hg1 hk R hε] with N h hs
  intro n hn hnd x y hx hy hw hz hx0 hy0 r l hh
  have hp := hs.1
  have hq := hs.2.1
  have hstate := h n hn (by omega) x y ⟨hx, hw⟩ ⟨hy, hz⟩ hx0 hy0 hh
  refine Averaging.unscale hq (certificate hg0 hg1 he hq (loss_nonneg ..) (loss_nonneg ..)
    (OutputDivergence.affine hn x y hx0 hy0 ha hb hp.le hq.le)
    hstate.cost hstate.difference hstate.common) ?_
  have hsmall := hs.2.2
  unfold R ratio at hsmall
  unfold ratio
  linarith only [hsmall]

end Letters.Channel.Printed
