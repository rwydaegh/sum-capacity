import Letters.Rows
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Pilot splits and uniform rate loss

Except for the final conversion to `Rates.pair`, all rates, informations and
entropy errors are doubled per use. The scalar noise parameter t is unchanged.
The information comparisons, the existence of the pilot and a matching
representative, and the normalized power estimate are external to this algebra.
-/

namespace Letters

/-- Decreasing any of the four layer rates preserves all eight upper bounds. -/
theorem Rows.Allows.downward {x : Rows} {r q : Rates} (h : x.Allows r)
    (hn : q.Nonneg) (hs₁ : q.s₁ ≤ r.s₁) (ht₁ : q.t₁ ≤ r.t₁)
    (hs₂ : q.s₂ ≤ r.s₂) (ht₂ : q.t₂ ≤ r.t₂) : x.Allows q :=
  ⟨hn, hs₁.trans h.a₁, (add_le_add hs₁ ht₁).trans h.b₁, (add_le_add hs₁ ht₂).trans h.c₁,
   (add_le_add (add_le_add hs₁ ht₁) ht₂).trans h.d₁,
   hs₂.trans h.a₂, (add_le_add hs₂ ht₂).trans h.b₂, (add_le_add hs₂ ht₁).trans h.c₂,
   (add_le_add (add_le_add hs₂ ht₂) ht₁).trans h.d₂⟩

namespace Approximation

private theorem trim {s k z : ℝ} (hs : 0 ≤ s) (hk : 0 ≤ k)
    (hz : 0 ≤ z) (hle : z ≤ s + k) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a ≤ s ∧ b ≤ k ∧ a + b = z := by
  rcases le_total z s with h | h
  · exact ⟨z, 0, hz, le_rfl, h, hk, add_zero _⟩
  · exact ⟨s, z - s, hs, sub_nonneg.mpr h, le_rfl, by linarith, by linarith⟩

/-- A lower bound on both achieved rates suffices for exact membership. -/
theorem exact_pair {x : Rows} {r : Rates} {z₁ z₂ : ℝ} (h : x.Allows r)
    (hz₁ : 0 ≤ z₁) (hz₂ : 0 ≤ z₂) (h₁ : z₁ ≤ r.s₁ + r.t₁) (h₂ : z₂ ≤ r.s₂ + r.t₂) :
    ∃ q : Rates, x.Allows q ∧ q.s₁ + q.t₁ = z₁ ∧ q.s₂ + q.t₂ = z₂ := by
  obtain ⟨a, b, ha, hb, ha', hb', hab⟩ := trim h.nonneg.s₁ h.nonneg.t₁ hz₁ h₁
  obtain ⟨c, d, hc, hd, hc', hd', hcd⟩ := trim h.nonneg.s₂ h.nonneg.t₂ hz₂ h₂
  exact ⟨⟨a, b, c, d⟩, h.downward ⟨ha, hb, hc, hd⟩ ha' hb' hc' hd', hab, hcd⟩

/-- One receiver, in the order private, own, private plus opposite common, all. -/
structure Four where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ

def first (x : Rows) : Four := ⟨x.a₁, x.b₁, x.c₁, x.d₁⟩
def second (x : Rows) : Four := ⟨x.a₂, x.b₂, x.c₂, x.d₂⟩

structure Four.Nonneg (x : Four) : Prop where
  a : 0 ≤ x.a
  b : 0 ≤ x.b
  c : 0 ≤ x.c
  d : 0 ≤ x.d

/-- The transition from x to y can decrease each row by at most δ. -/
structure Four.Erodes (x y : Four) (δ : ℝ) : Prop where
  a : x.a ≤ y.a + δ
  b : x.b ≤ y.b + δ
  c : x.c ≤ y.c + δ
  d : x.d ≤ y.d + δ

theorem Four.Erodes.trans {x y z : Four} {δ η : ℝ}
    (h : x.Erodes y δ) (k : y.Erodes z η) : x.Erodes z (δ + η) := by
  constructor
  · linarith only [h.a, k.a]
  · linarith only [h.b, k.b]
  · linarith only [h.c, k.c]
  · linarith only [h.d, k.d]

/-- Separate approximation errors for the positive and negative entropy. -/
theorem entropy_difference {p p' n n' δ η : ℝ} (hp : p ≤ p' + δ) (hn : n' ≤ n + η) :
    p - n ≤ p' - n' + (δ + η) := by linarith

def tests (s k other : ℝ) : Four := ⟨s, s + k, s + other, s + k + other⟩

/-- The unconditioned direct information is I. The opposite pilot has
information J and residual information e. Giving the opposite label improves
the direct test. Giving the own label costs at most K in either test.
The last equality encodes the crossed entropy identity F = H(O) - J + e. -/
structure Pilot (x : Four) (r K J I e f : ℝ) : Prop where
  K_nonneg : 0 ≤ K
  K_le : K ≤ r
  e_nonneg : 0 ≤ e
  fano : r ≤ I + f
  direct : I ≤ x.b
  own_given_other : x.b ≤ x.a + K
  own : x.d ≤ x.c + K
  crossed : x.d = I + J - e

theorem Pilot.split {x : Four} {r K J I e f : ℝ} (h : Pilot x r K J I e f) :
    (tests (r - K) K J).Erodes x (f + e) := by
  constructor <;> simp only [tests]
  · linarith only [h.fano, h.direct, h.own_given_other, h.e_nonneg]
  · linarith only [h.fano, h.direct, h.e_nonneg]
  · linarith only [h.fano, h.crossed, h.own]
  · linarith only [h.fano, h.crossed]

noncomputable def clip (δ a : ℝ) : ℝ := max (a - δ) 0

theorem clip_nonneg (δ a : ℝ) : 0 ≤ clip δ a := le_max_right _ _

/-- A sum of separately clipped layers never exceeds the clipped sum.
Only nonnegativity of the original layers is needed in addition to δ ≥ 0. -/
theorem clip_add {δ a b : ℝ} (hδ : 0 ≤ δ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    clip δ a + clip δ b ≤ clip δ (a + b) := by
  have h := le_max_left (a + b - δ) (0 : ℝ)
  have h' := le_max_right (a + b - δ) (0 : ℝ)
  unfold clip
  rcases le_total (a - δ) 0 with h₁ | h₁ <;>
    rcases le_total (b - δ) 0 with h₂ | h₂ <;>
    simp only [max_eq_left, max_eq_right, h₁, h₂] <;> linarith

theorem clip_le {a δ b : ℝ} (hb : 0 ≤ b) (h : a ≤ b + δ) : clip δ a ≤ b :=
  max_le (by linarith) hb

theorem Four.Erodes.clipped {x : Four} {s k j δ : ℝ}
    (h : (tests s k j).Erodes x δ) (hx : x.Nonneg)
    (hs : 0 ≤ s) (hk : 0 ≤ k) (hj : 0 ≤ j) (hδ : 0 ≤ δ) :
    clip δ s ≤ x.a ∧ clip δ s + clip δ k ≤ x.b ∧
    clip δ s + clip δ j ≤ x.c ∧ clip δ s + clip δ k + clip δ j ≤ x.d := by
  refine ⟨clip_le hx.a h.a, (clip_add hδ hs hk).trans (clip_le hx.b h.b),
    (clip_add hδ hs hj).trans (clip_le hx.c h.c), ?_⟩
  exact (add_le_add_left (clip_add hδ hs hk) _).trans
    ((clip_add hδ (add_nonneg hs hk) hj).trans (clip_le hx.d h.d))

/-- Receiver data before the pilot split and after all approximation steps.
R is the requested rate, r the code rate, K and J the own and opposite common
rates. The two uses of f can have different signs in the rate estimates. -/
structure Receiver (y : Four) (R r K J f δ : ℝ) : Prop where
  code : R - f ≤ r
  nonneg : y.Nonneg
  comparison : ∃ (x : Four) (I e η : ℝ),
    Pilot x r K J I e f ∧ x.Erodes y η ∧ f + e + η ≤ δ

theorem Receiver.bounds {y : Four} {R r K J f δ : ℝ}
    (h : Receiver y R r K J f δ) :
    0 ≤ r - K ∧ 0 ≤ K ∧ (tests (r - K) K J).Erodes y δ := by
  obtain ⟨x, I, e, η, hp, he, hδ⟩ := h.comparison
  have hh := hp.split.trans he
  refine ⟨sub_nonneg.mpr hp.K_le, hp.K_nonneg, ?_⟩
  constructor
  · linarith only [hh.a, hδ]
  · linarith only [hh.b, hδ]
  · linarith only [hh.c, hδ]
  · linarith only [hh.d, hδ]

theorem clipped_rate {R r K f δ ε : ℝ} (hc : R - f ≤ r) (hε : f + 2 * δ ≤ ε) :
    max (R - ε) 0 ≤ clip δ (r - K) + clip δ K := by
  refine max_le ?_ (add_nonneg (clip_nonneg _ _) (clip_nonneg _ _))
  unfold clip
  linarith only [hc, hε, le_max_left (r - K - δ) (0 : ℝ), le_max_left (K - δ) (0 : ℝ)]

/-- Both senders use the same clipping threshold. The two crossed pilot rates
are identified before clipping. A zero target requires no positivity assumption. -/
theorem approximate {y : Rows} {R₁ R₂ r₁ r₂ K₁ K₂ f δ ε : ℝ}
    (h₁ : Receiver (first y) R₁ r₁ K₁ K₂ f δ)
    (h₂ : Receiver (second y) R₂ r₂ K₂ K₁ f δ)
    (hδ : 0 ≤ δ) (hε : f + 2 * δ ≤ ε) :
    ∃ q : Rates, y.Allows q ∧
      q.s₁ + q.t₁ = max (R₁ - ε) 0 ∧ q.s₂ + q.t₂ = max (R₂ - ε) 0 := by
  obtain ⟨hs₁, hk₁, u⟩ := h₁.bounds
  obtain ⟨hs₂, hk₂, v⟩ := h₂.bounds
  obtain ⟨a, b, c, d⟩ := u.clipped h₁.nonneg hs₁ hk₁ hk₂ hδ
  obtain ⟨a', b', c', d'⟩ := v.clipped h₂.nonneg hs₂ hk₂ hk₁ hδ
  have h : y.Allows ⟨clip δ (r₁ - K₁), clip δ K₁, clip δ (r₂ - K₂), clip δ K₂⟩ :=
    ⟨⟨clip_nonneg _ _, clip_nonneg _ _, clip_nonneg _ _, clip_nonneg _ _⟩,
      a, b, c, d, a', b', c', d'⟩
  exact exact_pair h (le_max_right _ _) (le_max_right _ _)
    (clipped_rate (K := K₁) h₁.code hε) (clipped_rate (K := K₂) h₂.code hε)

/-- A zero available sum forces both nonnegative layers to vanish. -/
theorem zero_layers {s k : ℝ} (hs : 0 ≤ s) (hk : 0 ≤ k) (h : s + k ≤ 0) :
    s = 0 ∧ k = 0 := by constructor <;> linarith

/-- Uniform arithmetic for matrix channels. Each of the two log(1+t) terms
pays for one operation, first the pilot and then the independent jitters.
The representative costs 2t on each side of an entropy difference. -/
theorem row_loss {D t : ℝ} (hD : 1 ≤ D) (ht : 0 ≤ t) :
    2*t + D * Real.log (1+t) +
      (D * Real.log (1+t) + 4*t + D * Real.log (1+5*D*t)) ≤ 14*D^2*t := by
  have hd : 0 ≤ D := by linarith
  have hdt := mul_nonneg hd ht
  have h₁ := mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (show 0 < 1+t by linarith)) hd
  have h₂ := mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (show 0 < 1+5*D*t by linarith)) hd
  have h₃ := mul_le_mul_of_nonneg_right hD ht
  have h₄ := mul_le_mul_of_nonneg_right hD hdt
  linarith only [h₁, h₂, h₃, h₄, mul_nonneg hd hdt]

/-- Supply row comparisons in the order jitter, representative, scaling.
No regularity or strict positivity of a channel matrix or budget is required
in this implication. -/
theorem matrix_receiver {x jitter rep y : Four} {D t R r K J I e : ℝ}
    (hD : 1 ≤ D) (ht : 0 ≤ t) (hcode : R - 2*t ≤ r)
    (hp : Pilot x r K J I e (2*t)) (he : e ≤ D * Real.log (1+t))
    (hj : x.Erodes jitter (D * Real.log (1+t)))
    (hr : jitter.Erodes rep (4*t))
    (hs : rep.Erodes y (D * Real.log (1+5*D*t))) (hy : y.Nonneg) :
    Receiver y R r K J (2*t) (14*D^2*t) := by
  refine ⟨hcode, hy, x, I, e, _, hp, (hj.trans hr).trans hs, ?_⟩
  linarith only [he, row_loss hD ht]

theorem sender_loss {D t : ℝ} (hD : 1 ≤ D) (ht : 0 ≤ t) :
    2*t + 2*(14*D^2*t) ≤ 30*D^2*t := by
  have hd : 1 ≤ D^2 := by nlinarith
  linarith only [mul_le_mul_of_nonneg_right hd ht]

/-- The matrix construction delivers the exact requested pair after backoff,
still in doubled units. -/
theorem matrix_approximate {y : Rows} {D t R₁ R₂ r₁ r₂ K₁ K₂ ε : ℝ}
    (hD : 1 ≤ D) (ht : 0 ≤ t) (hε : 30*D^2*t ≤ ε)
    (h₁ : Receiver (first y) R₁ r₁ K₁ K₂ (2*t) (14*D^2*t))
    (h₂ : Receiver (second y) R₂ r₂ K₂ K₁ (2*t) (14*D^2*t)) :
    ∃ q : Rates, y.Allows q ∧
      q.s₁ + q.t₁ = max (R₁ - ε) 0 ∧ q.s₂ + q.t₂ = max (R₂ - ε) 0 :=
  approximate h₁ h₂ (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) ht)
    ((sender_loss hD ht).trans hε)

/-- Conversion at the boundary with the ordinary-rate region. Here R₁, R₂
and ε are ordinary nats per use. The receiver hypotheses still use doubled
information and doubled code and pilot rates. -/
theorem ordinary_pair {y : Rows} {D t R₁ R₂ r₁ r₂ K₁ K₂ ε : ℝ}
    (hD : 1 ≤ D) (ht : 0 ≤ t) (htε : t ≤ ε / (20*D^2))
    (h₁ : Receiver (first y) (2*R₁) r₁ K₁ K₂ (2*t) (14*D^2*t))
    (h₂ : Receiver (second y) (2*R₂) r₂ K₂ K₁ (2*t) (14*D^2*t)) :
    ∃ q : Rates, y.Allows q ∧ q.pair = (max (R₁ - ε) 0, max (R₂ - ε) 0) := by
  have hd : 0 < 20*D^2 := by nlinarith
  have hε : 30*D^2*t ≤ 2*ε := by
    linarith only [(le_div_iff₀ hd).mp htε, mul_nonneg (sq_nonneg D) ht]
  obtain ⟨q, hq, ha, hb⟩ := matrix_approximate hD ht hε h₁ h₂
  have half (R : ℝ) : max (2*R - 2*ε) 0 / 2 = max (R - ε) 0 := by
    rcases le_total R ε with h | h
    · rw [max_eq_right (by linarith : 2*R - 2*ε ≤ 0),
        max_eq_right (by linarith : R - ε ≤ 0), zero_div]
    · rw [max_eq_left (by linarith : 0 ≤ 2*R - 2*ε),
        max_eq_left (by linarith : 0 ≤ R - ε)]
      linarith
  exact ⟨q, hq, by unfold Rates.pair; rw [ha, hb, half, half]⟩

/-- For a normalized signal of power u after both jitters, the squared common
scale is 1/(1+5Dt). Restoring the physical budget P gives zero at P = 0 and
strict slack at every positive P. This uses only the normalized power estimate,
so no step divides by P. -/
theorem physical_power {D t P u : ℝ} (hD : 1 ≤ D) (ht : 0 < t)
    (hP : 0 ≤ P) (hu : 0 ≤ u) (hub : u ≤ 1 + 4*D*t) :
    0 ≤ P * (u / (1 + 5*D*t)) ∧ P * (u / (1 + 5*D*t)) ≤ P ∧
    (P = 0 → P * (u / (1 + 5*D*t)) = 0) ∧
    (0 < P → P * (u / (1 + 5*D*t)) < P) := by
  have hdt := mul_pos (show 0 < D by linarith) ht
  have hd : 0 < 1 + 5*D*t := by linarith
  have h : u / (1 + 5*D*t) < 1 := (div_lt_one hd).mpr (by linarith)
  refine ⟨mul_nonneg hP (div_nonneg hu hd.le), ?_, ?_, ?_⟩
  · simpa only [mul_one] using mul_le_mul_of_nonneg_left h.le hP
  · intro hzero
    rw [hzero, zero_mul]
  · intro hpos
    simpa only [mul_one] using mul_lt_mul_of_pos_left h hpos

end Approximation
end Letters
