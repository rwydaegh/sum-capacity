import Letters.Rows
import Letters.Phases

/-! The three-phase construction of §3.5 at the level of information rows.
Only the averaged rows need to allow the chosen split. The entropy estimates
and the interpretation of allowed splits as achievable rates are inputs. -/

open Filter
open scoped Topology

namespace Letters
open Phases

namespace Rows

def B (x : Rows) := x.S + x.T
def t (x : Rows) := x.T - x.S
def z (x : Rows) := x.D - x.S

def blend (θ v : ℝ) (x y w : Rows) : Rows :=
  ⟨mix θ v x.a₁ y.a₁ w.a₁, mix θ v x.b₁ y.b₁ w.b₁,
   mix θ v x.c₁ y.c₁ w.c₁, mix θ v x.d₁ y.d₁ w.d₁,
   mix θ v x.a₂ y.a₂ w.a₂, mix θ v x.b₂ y.b₂ w.b₂,
   mix θ v x.c₂ y.c₂ w.c₂, mix θ v x.d₂ y.d₂ w.d₂⟩

private theorem mix_add (θ v a b c d e f : ℝ) :
    mix θ v a b c + mix θ v d e f = mix θ v (a+d) (b+e) (c+f) := by
  unfold mix
  ring

private theorem mix_sub (θ v a b c d e f : ℝ) :
    mix θ v a b c - mix θ v d e f = mix θ v (a-d) (b-e) (c-f) := by
  unfold mix
  ring

variable {θ v : ℝ} {x y w : Rows}

theorem blend_valid (hx : x.Valid) (hy : y.Valid) (hw : w.Valid)
    (hθ : 0 ≤ θ) (he : 0 ≤ v * θ) (hb : 0 ≤ 1 - (1 + v) * θ) :
    (blend θ v x y w).Valid := by
  have mono : ∀ {a b c d e f : ℝ}, a ≤ d → b ≤ e → c ≤ f →
      mix θ v a b c ≤ mix θ v d e f := by
    intro a b c d e f ha hd hc
    exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left ha hb)
      (mul_le_mul_of_nonneg_left hd hθ)) (mul_le_mul_of_nonneg_left hc he)
  have nn : ∀ {a b c : ℝ}, 0 ≤ a → 0 ≤ b → 0 ≤ c → 0 ≤ mix θ v a b c := by
    intro a b c ha hd hc
    have hz : mix θ v 0 0 0 = 0 := by simp [mix]
    exact hz ▸ mono ha hd hc
  refine ⟨nn hx.a₁_nonneg hy.a₁_nonneg hw.a₁_nonneg,
    nn hx.a₂_nonneg hy.a₂_nonneg hw.a₂_nonneg,
    mono hx.a₁_le_c₁ hy.a₁_le_c₁ hw.a₁_le_c₁, mono hx.a₂_le_c₂ hy.a₂_le_c₂ hw.a₂_le_c₂,
    mono hx.c₁_le_d₁ hy.c₁_le_d₁ hw.c₁_le_d₁, mono hx.c₂_le_d₂ hy.c₂_le_d₂ hw.c₂_le_d₂,
    ?_, ?_⟩
  · simp only [blend, mix_add, mix_sub]
    exact mono hx.b₁_bound hy.b₁_bound hw.b₁_bound
  · simp only [blend, mix_add, mix_sub]
    exact mono hx.b₂_bound hy.b₂_bound hw.b₂_bound

theorem blend_B : (blend θ v x y w).B = mix θ v x.B y.B w.B := by
  simp only [B, S, T, blend, mix_add]

theorem blend_corner (hx : x.Valid) (hy : y.Valid) (hw : w.Valid)
    (hz : x.z = 0) (h : Balanced θ v x.t y.t w.t y.z w.z) :
    let b := blend θ v x y w
    b.Allows b.corner ∧ b.corner.sum = mix θ v x.B y.B w.B / 4 := by
  intro b
  obtain ⟨hθ, he, hb, ht, hd⟩ := h
  have hst : b.S = b.T := by
    apply Eq.symm
    apply sub_eq_zero.mp
    simpa only [b, blend, S, T, mix_add, mix_sub, t] using ht
  have htd : b.T = b.D := by
    rw [← hst]
    apply Eq.symm
    apply sub_eq_zero.mp
    have hd' : mix θ v x.z y.z w.z = 0 := by rw [hz]; exact hd
    simpa only [b, blend, S, D, mix_add, mix_sub, z] using hd'
  refine ⟨corner_allows (blend_valid hx hy hw hθ.le he.le hb.le) hst htd, ?_⟩
  rw [corner_sum hst htd, ← blend_B]
  rfl

theorem blend_witness (hx : x.Valid) (hy : y.Valid) (hw : w.Valid)
    (hz : x.z = 0) (h : Balanced θ v x.t y.t w.t y.z w.z)
    (N Q U L V : ℝ) (hB : x.B = 4 * U - L + V) :
    ∃ s : Rates, (blend θ v x y w).Allows s ∧
      N * Q * (U - s.sum) = N * Q / 4 * (L - V) +
        N * θ / 4 * (Q * (x.B - y.B) + v * (Q * (x.B - w.B))) := by
  obtain ⟨hs, he⟩ := blend_corner hx hy hw hz h
  refine ⟨_, hs, ?_⟩
  rw [he]
  exact scaled_deficit _ _ _ _ _ _ _ _ _ _ hB

end Rows

namespace Construction

structure Data where
  N : ℝ
  Q : ℝ
  U : ℝ
  V : ℝ
  r : ℝ
  base : Rows
  rev : Rows
  marked : Rows

noncomputable def Data.v (d : Data) := ratio d.rev.z d.marked.z
noncomputable def Data.θ (d : Data) := theta d.base.t d.rev.t d.marked.t d.v
noncomputable def Data.rows (d : Data) := Rows.blend d.θ d.v d.base d.rev d.marked

/-- The marked cost needs only an upper envelope. For the paper take
a = 1/g - g, m = m₀ and error of order √(log x / x), with m absorbed. -/
structure Inputs (d : ℕ → Data) (a L A m β : ℝ) : Prop where
  ha : 0 < a
  hL : 0 < L
  size : Tendsto (fun n => (d n).N) atTop atTop
  marks : Tendsto (fun n => (d n).N * (d n).r) atTop atTop
  valid : ∀ᶠ n in atTop, (d n).base.Valid ∧ (d n).rev.Valid ∧ (d n).marked.Valid ∧
    (d n).base.z = 0 ∧ (d n).base.B = 4 * (d n).U - L + (d n).V ∧ 0 < (d n).Q
  t₀ : Tendsto (fun n => (d n).N * (d n).base.t) atTop (𝓝 a)
  tR : Tendsto (fun n => (d n).rev.t) atTop (𝓝 (-2 * L))
  zR : Tendsto (fun n => (d n).rev.z) atTop (𝓝 (-L))
  zE : Tendsto (fun n => (d n).marked.z / (d n).r) atTop (𝓝 1)
  tE : Tendsto (fun n => ((d n).base.t - (d n).marked.t) / (d n).r) atTop (𝓝 0)
  reference : Tendsto (fun n => (d n).N * (d n).Q * (L - (d n).V)) atTop (𝓝 A)
  reversed : Tendsto (fun n => (d n).Q * ((d n).base.B - (d n).rev.B)) atTop (𝓝 m)
  marked : ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 (m * β)) ∧
    ∀ᶠ n in atTop, (d n).Q * ((d n).base.B - (d n).marked.B) ≤ (d n).r * e n

variable {d : ℕ → Data} {a L A m β : ℝ}

/-- The exact split is feasible at each sufficiently large index. The
threshold for the estimate can also depend on the requested tolerance. -/
theorem eventually_witness (h : Inputs d a L A m β) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∃ s : Rates, (d n).rows.Allows s ∧
      (d n).N * (d n).Q * ((d n).U - s.sum) ≤ A / 4 + a / (8 * L) * m * (1 + L * β) + ε := by
  obtain ⟨e, he, hcost⟩ := h.marked
  obtain ⟨hvr, hθ, _, _, _, hbal⟩ := weight_limits (fun n => (d n).N)
    (fun n => (d n).r) (fun n => (d n).base.t) (fun n => (d n).rev.t)
    (fun n => (d n).marked.t) (fun n => (d n).rev.z) (fun n => (d n).marked.z)
    h.ha h.hL h.size h.marks h.t₀ h.tR h.zR h.zE h.tE
  let bound := fun n => (d n).N * (d n).Q * (L - (d n).V) / 4 +
    (d n).N * (d n).θ / 4 *
      ((d n).Q * ((d n).base.B - (d n).rev.B) + (d n).v * (d n).r * e n)
  have hlim : Tendsto bound atTop (𝓝 (A / 4 + a / (8 * L) * m * (1 + L * β))) := by
    rw [show A / 4 + a / (8 * L) * m * (1 + L * β) =
      A / 4 + a / (2 * L) / 4 * (m + L * (m * β)) by
        rw [div_div]
        rw [show 2 * L * 4 = 8 * L by ring]
        ring]
    exact (h.reference.div_const 4).add ((hθ.div_const 4).mul (h.reversed.add (hvr.mul he)))
  filter_upwards [h.valid, hbal, hcost, h.size.eventually (eventually_gt_atTop 0),
    hlim.eventually (gt_mem_nhds (lt_add_of_pos_right _ hε))] with n hn hb hc hN he'
  obtain ⟨hx, hy, hw, hz, hB, _⟩ := hn
  obtain ⟨s, hs, hid⟩ := Rows.blend_witness hx hy hw hz hb (d n).N (d n).Q (d n).U L (d n).V hB
  refine ⟨s, hs, le_trans ?_ he'.le⟩
  have hp : 0 < (d n).θ := hb.1
  have hv : 0 < (d n).v := pos_of_mul_pos_left hb.2.1 hp.le
  rw [hid]
  unfold bound
  rw [div_mul_eq_mul_div, mul_assoc (d n).v (d n).r]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hc hv.le))
    (div_nonneg (mul_pos hN hp).le (by norm_num)))

/-- The extra premise is the operational step from admissible splits to H.
The conclusion has the form of Comparison.upper. -/
theorem upper_bound (h : Inputs d a L A m β) (H : ℕ → ℝ)
    (hH : ∀ᶠ n in atTop, ∀ s : Rates, (d n).rows.Allows s → s.sum ≤ H n) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      (d n).N * (d n).Q * ((d n).U - H n) ≤ A / 4 + a / (8 * L) * m * (1 + L * β) + ε := by
  intro ε hε
  filter_upwards [eventually_witness h ε hε, hH, h.valid,
    h.size.eventually (eventually_gt_atTop 0)] with n hw hn hv hN
  obtain ⟨s, hs, hle⟩ := hw
  exact le_trans (mul_le_mul_of_nonneg_left (sub_le_sub_left (hn s hs) _)
    (mul_pos hN hv.2.2.2.2.2).le) hle

end Construction
end Letters
