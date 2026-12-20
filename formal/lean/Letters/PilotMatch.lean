import Letters.PilotGrid
import Letters.JoinLetters

/-! A single finite list of pilot tuples for both receivers. The list
records both orderings of the senders. Independent repetition is needed
only for the final inputs, after choosing the gains and applying the
power correction. -/

noncomputable section

namespace Letters.Pilot

open Channel FourProfiles Approximation

/-- The length belongs to the tuple. No channel coefficient or power
budget is part of the index of the family. -/
structure Tuple (t : ℝ) where
  n : ℕ
  hn : 0 < n
  x : Parts n
  y : Parts n
  hx : x.bounded t
  hy : y.bounded t

variable {t ε : ℝ} {a b : Tuple t}

/-- A common representative must serve both receiver orders. -/
def Matched (a b : Tuple t) : Prop :=
  Matches (fun z : Tuple t => profile t z.x z.y) (fun z => power z.x z.y) t a b ∧
  Matches (fun z : Tuple t => profile t z.y z.x) (fun z => power z.y z.x) t a b

private theorem finite_two {A : Type*} (f : A → Profile) (p : A → Coeff) (rev : A → A)
    {B : ℝ} (ht : 0 < t) (ht' : t ≤ 1) (hf : ∀ a i z, |f a i z| ≤ B)
    (hp : ∀ a i, |p a i| ≤ B)
    (hosc : ∀ a i z w, |f a i z - f a i w| ≤ oscillation t z w) :
    ∃ s : Finset A, ∀ a, ∃ b ∈ s, Matches f p t a b ∧ Matches (f ∘ rev) (p ∘ rev) t a b := by
  let : CompactSpace Direction := isCompact_iff_compactSpace.mp hemisphere_compact
  let orient (z : A) (u : Bool) := if u then z else rev z
  let F (z : A) (i : Bool × Fin 4) := f (orient z i.1) i.2
  let G (z : A) (i : Bool × Fin 4) := p (orient z i.1) i.2
  have he := equicontinuous_of_oscillation f ht ht' hosc
  have hF : Equicontinuous (fun z : A × (Bool × Fin 4) => F z.1 z.2) :=
    he.comp fun z : A × (Bool × Fin 4) => (orient z.1 z.2.1, z.2.2)
  obtain ⟨s, hs⟩ := Profiles.finite_representatives F G
    (fun z i u => hf (orient z i.1) i.2 u) (fun z i => hp (orient z i.1) i.2) hF ht
  refine ⟨s, fun z => ?_⟩
  obtain ⟨w, hw, h₁, h₂⟩ := hs z
  exact ⟨w, hw, ⟨fun i => h₁ (true, i), fun j => h₂ (true, j)⟩,
    ⟨fun i => h₁ (false, i), fun j => h₂ (false, j)⟩⟩

/-- The selected tuples can have different lengths. All those lengths
divide the same positive d, chosen before the physical channel. -/
theorem representative_list (ht : 0 < t) (ht' : t ≤ 1) :
    ∃ (d : ℕ) (s : Finset (Tuple t)), 0 < d ∧ (∀ b ∈ s, b.n ∣ d) ∧
      ∀ a : Tuple t, ∃ b ∈ s, Matched a b := by
  let rev (z : Tuple t) : Tuple t := ⟨z.n, z.hn, z.y, z.x, z.hy, z.hx⟩
  obtain ⟨s, hs⟩ := finite_two (A := Tuple t) (B := gridBound t)
    (fun z => profile t z.x z.y) (fun z => power z.x z.y) rev ht ht'
    (fun z => profile_bound ht ht' z.hn z.hx z.hy)
    (fun z => power_bound ht z.hx z.hy)
    (fun z => profile_oscillation ht ht' z.hn z.hx z.hy)
  obtain ⟨d, hd, hdiv⟩ := Profiles.common_length s Tuple.n Tuple.hn
  refine ⟨d, s, hd, ?_, hs⟩
  intro z hz
  obtain ⟨k, _, hk⟩ := hdiv z hz
  exact ⟨k, hk.symm⟩

/-- Each pair of inputs has one representative for both receiver
orders. The input pair can have any positive dimension. -/
theorem representatives (ht : 0 < t) (ht' : t ≤ 1) :
    ∃ d : ℕ, 0 < d ∧ ∀ a : Tuple t, ∃ b : Tuple t, b.n ∣ d ∧ Matched a b := by
  obtain ⟨d, _, hd, hdiv, hs⟩ := representative_list ht ht'
  refine ⟨d, hd, fun z => ?_⟩
  obtain ⟨w, hw, h⟩ := hs z
  exact ⟨w, hdiv w hw, h⟩

private theorem tau_le_one (l : ℝ) : τ l ^ 2 ≤ 1 := by
  rw [τ, inv_pow, Real.sq_sqrt (by positivity)]
  exact inv_le_one_of_one_le₀ (le_add_of_nonneg_right (sq_nonneg _))

/-- The transmitter coefficients come from the original channel. Use the
same coefficients with the representative, including when a gain is zero. -/
theorem Matched.power_bound {l m : ℝ} (h : Matched a b) (ht : 0 ≤ t)
    (hx : a.x.p + τ l ^ 2 * a.x.q ≤ 1) (hy : a.y.p + τ m ^ 2 * a.y.q ≤ 1) :
    b.x.p + t + τ l ^ 2 * (b.x.q + t) ≤ 1 + 4*t ∧
    b.y.p + t + τ m ^ 2 * (b.y.q + t) ≤ 1 + 4*t :=
  ⟨h.1.power_bound 0 1 ht (tau_le_one l) hx, h.2.power_bound 0 1 ht (tau_le_one m) hy⟩

/-- Only the realized input pair has to be repeated. All eight rates and
both powers per use are unchanged by this step. -/
theorem repeat_pair {n d : ℕ} (hn : 0 < n) (hd : 0 < d) (hdiv : n ∣ d) (x y : Input n) :
    ∃ X Y : Input d, X.power = x.power ∧ Y.power = y.power ∧
      ∀ a b : ℝ, rows a b X Y = rows a b x y := by
  let c := repeatTo hn hd hdiv
  exact ⟨c.copy x, c.copy y, c.power x, c.power y, fun a b => c.rows_eq a b x y⟩

/-- For each receiver, compare the code and the selected pilot tuple
in that receiver's order. Then apply one rate backoff to the four
layers shared by the two tests. -/
theorem deliver {T₁ T₂ : Uniform.Tests} {y : Rows} {R₁ R₂ r₁ r₂ K₁ K₂ : ℝ}
    (ht : 0 ≤ t) (hε : 10*t ≤ ε) (h : Matched a b)
    (h₁ : Uniform.Original T₁ (profile t a.x a.y) R₁ r₁ K₁ K₂ t)
    (h₂ : Uniform.Original T₂ (profile t a.y a.x) R₂ r₂ K₂ K₁ t)
    (hs : (T₁.eval (profile t b.x b.y)).Erodes (first y) (Real.log (1+4*t)))
    (hs' : (T₂.eval (profile t b.y b.x)).Erodes (second y) (Real.log (1+4*t)))
    (hy : (first y).Nonneg) (hy' : (second y).Nonneg) :
    ∃ q : Rates, y.Allows q ∧ q.pair = (max (R₁-ε) 0, max (R₂-ε) 0) := by
  obtain ⟨hk₁, hl₁, u⟩ := Uniform.one_receiver ht h.1 h₁ hs
  obtain ⟨hk₂, hl₂, v⟩ := Uniform.one_receiver ht h.2 h₂ hs'
  have hδ : 0 ≤ 9 * t := by positivity
  obtain ⟨a₁, b₁, c₁, d₁⟩ := u.clipped hy (sub_nonneg.mpr hl₁) hk₁ hk₂ hδ
  obtain ⟨a₂, b₂, c₂, d₂⟩ := v.clipped hy' (sub_nonneg.mpr hl₂) hk₂ hk₁ hδ
  have hr : y.Allows ⟨clip (9*t) (r₁-K₁), clip (9*t) K₁, clip (9*t) (r₂-K₂), clip (9*t) K₂⟩ :=
    ⟨⟨clip_nonneg _ _, clip_nonneg _ _, clip_nonneg _ _, clip_nonneg _ _⟩,
      a₁, b₁, c₁, d₁, a₂, b₂, c₂, d₂⟩
  have hh {R r K : ℝ} (hc : R - t ≤ r / 2) :
      2 * max (R - ε) 0 ≤ clip (9*t) (r-K) + clip (9*t) K := by
    rw [mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
    apply max_le
    · unfold clip
      linarith only [hc, hε, le_max_left (r-K-9*t) (0:ℝ), le_max_left (K-9*t) (0:ℝ)]
    · rw [mul_zero]
      exact add_nonneg (clip_nonneg _ _) (clip_nonneg _ _)
  obtain ⟨q, hq, hq₁, hq₂⟩ := exact_pair hr
    (mul_nonneg (by norm_num) (le_max_right _ _)) (mul_nonneg (by norm_num) (le_max_right _ _))
    (hh (K := K₁) h₁.nearby) (hh (K := K₂) h₂.nearby)
  refine ⟨q, hq, Prod.ext ?_ ?_⟩ <;> simp only [Rates.pair] <;> linarith only [hq₁, hq₂]

end Letters.Pilot
