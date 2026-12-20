import Letters.ExtractCode
import Letters.PackingDecoder
import Letters.StrictRates

/-! A finite pair of senders with strict power and information margins
gives ordinary operational codes. One common and one private index per
sender are used throughout all repetitions. -/
noncomputable section

namespace Letters.Packing
open Real MeasureTheory Filter Operational
open scoped Topology

variable {n : ℕ} {a b P Q δ : ℝ} (u v : Sender n)

private theorem budget_pos (hn : 0 < n)
    (hP : (∫ i, ‖u.X i.2‖ ^ 2 ∂u.joint.dist) < (n : ℝ) * P) :
    0 < P :=
  pos_of_mul_pos_right ((integral_nonneg (fun _ => sq_nonneg _)).trans_lt hP)
    (Nat.cast_pos.mpr hn).le

/-- All four error contributions can use the same repetition count. -/
private theorem total_limit {f h : ℕ → ℝ}
    (hP : (∫ i, ‖u.X i.2‖ ^ 2 ∂u.joint.dist) < (n : ℝ) * P)
    (hQ : (∫ i, ‖v.X i.2‖ ^ 2 ∂v.joint.dist) < (n : ℝ) * Q)
    (hf : Tendsto f atTop (𝓝 0)) (hh : Tendsto h atTop (𝓝 0)) :
    Tendsto (fun m => f m + h m + u.powerRisk P m + v.powerRisk Q m) atTop (𝓝 0) := by
  simpa only [zero_add] using
    (((hf.add hh).add (u.powerRisk_tendsto hP)).add (v.powerRisk_tendsto hQ))

private theorem region_of_codes {r : Rates} (hn : 0 < n) (hr : r.Nonneg)
    {x y e : ℕ → ℝ} (hx : Tendsto x atTop (𝓝 r.pair.1))
    (hy : Tendsto y atTop (𝓝 r.pair.2)) (he : Tendsto e atTop (𝓝 0))
    (hcode : ∀ m : ℕ, ∃ U V : User (m * n), U.energy P ∧ V.energy Q ∧
      U.rate = x m ∧ V.rate = y m ∧ error a b U V ≤ e m) :
    r.pair ∈ region a b P Q := by
  refine ⟨div_nonneg (add_nonneg hr.s₁ hr.t₁) (by norm_num),
    div_nonneg (add_nonneg hr.s₂ hr.t₂) (by norm_num), ?_⟩
  intro ε hε N
  obtain ⟨m, hm, hmN, h₁, h₂, h₃⟩ := ((eventually_gt_atTop (0 : ℕ)).and
    ((eventually_ge_atTop N).and ((hx.eventually (lt_mem_nhds (sub_lt_self _ hε))).and
      ((hy.eventually (lt_mem_nhds (sub_lt_self _ hε))).and
        (he.eventually (gt_mem_nhds hε)))))).exists
  obtain ⟨U, V, hu, hv, hU, hV, herr⟩ := hcode m
  refine ⟨m * n, Nat.mul_pos hm hn, hmN.trans (Nat.le_mul_of_pos_right _ hn),
    U, V, hu, hv, ?_, ?_, herr.trans h₃.le⟩
  · rw [hU]
    exact h₁.le
  · rw [hV]
    exact h₂.le

private theorem active {s t d : ℝ} (hn : 0 < n) (hs : 0 ≤ s) (ht : 0 ≤ t) (hd : 0 ≤ d)
    (m : ℕ) (i j : Bool) (hc : 0 < count (Fin (size m n t)) (Fin (size m n s))
      (Fin (size m n d)) i j) :
    0 < rate n s t d i j := by
  refine lt_of_le_of_ne (rate_nonneg hs ht hd n i j) fun h => ?_
  exact hc.ne' (count_zero hn hs ht hd m h.symm)

/-- Each receiver has to recover only its own pair. The other sender's
private index is part of the transmission but is absent from the tests. -/
private def HasDecoder (a s t d p : ℝ) (m : ℕ) (ε : ℝ) : Prop :=
  let C := Fin (size m n t)
  let A := Fin (size m n s)
  let D := Fin (size m n d)
  let B := Fin (size m n p)
  ∃ read : u.Book C A m × v.Book D B m → (Fin m → Channel.Space n) → C × A,
    (∀ w, Measurable (read w)) ∧ ∀ i j, (u.blockLaw v C A D B m).real
      {w | read w.1 (u.word w.1.1 i + a • v.word w.1.2 j + w.2) ≠ i} ≤ ε

private theorem combine (r : Rates) (hn : 0 < n) (hr : r.Nonneg)
    (hP : (∫ i, ‖u.X i.2‖ ^ 2 ∂u.joint.dist) < (n : ℝ) * P)
    (hQ : (∫ i, ‖v.X i.2‖ ^ 2 ∂v.joint.dist) < (n : ℝ) * Q)
    {f h : ℕ → ℝ} (hf : Tendsto f atTop (𝓝 0)) (hh : Tendsto h atTop (𝓝 0))
    (h₁ : ∀ m, HasDecoder u v a r.s₁ r.t₁ r.t₂ r.s₂ m (f m))
    (h₂ : ∀ m, HasDecoder v u b r.s₂ r.t₂ r.t₁ r.s₁ m (h m)) :
    r.pair ∈ region a b P Q := by
  refine region_of_codes hn hr (tendsto_message_rate hn hr.s₁ hr.t₁)
    (tendsto_message_rate hn hr.s₂ hr.t₂) (total_limit u v hP hQ hf hh) ?_
  intro m
  let := size_nonempty m n hr.s₁
  let := size_nonempty m n hr.t₁
  let := size_nonempty m n hr.s₂
  let := size_nonempty m n hr.t₂
  obtain ⟨d, hd, hd'⟩ := h₁ m
  obtain ⟨e, he, he'⟩ := h₂ m
  exact u.extract_code v (budget_pos u hn hP).le (budget_pos v hn hQ).le d e hd he hd' he'

/-- For every sent pair at either receiver, the random experiment has a
single bound. The two summands concern a missed true tuple and accepted
wrong tuples, respectively. -/
def receiverRisk (a s t d δ : ℝ) (m : ℕ) :=
  (Measure.pi (fun _ : Fin m => truth u v a)).real (accept u v a (rate n s t d) δ m)ᶜ +
    ∑ i, ∑ j, (count (Fin (size m n t)) (Fin (size m n s)) (Fin (size m n d)) i j : ℝ) *
      exp (-(m : ℝ) * (rate n s t d i j + δ))

theorem receiverRisk_tendsto {s t d : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hd : 0 ≤ d)
    (hδ : 0 < δ)
    (h : ∀ i j, 0 < rate n s t d i j →
      rate n s t d i j + δ < u.output v a i j - v.residual a) :
    Tendsto (receiverRisk u v a s t d δ) atTop (𝓝 0) := by
  unfold receiverRisk
  simpa only [zero_add] using
    (miss u v a (rate n s t d) δ h).add (tendsto_sum_count_exp hs ht hd n hδ)

private theorem decoder_bound {s t d : ℝ} (p : ℝ) (hn : 0 < n)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hd : 0 ≤ d) (m : ℕ) :
    HasDecoder u v a s t d p m (receiverRisk u v a s t d δ m) := by
  let := size_nonempty m n hs
  let := size_nonempty m n ht
  refine ⟨decoder u v a (rate n s t d) δ m, ?_, ?_⟩
  · exact measurable_decoder_fixed u v a (rate n s t d) δ m
  · intro i j
    exact decoder_error u v a (rate n s t d) δ m i j (active hn hs ht hd m)

/-- A finite superposition letter with strict power budgets gives an
operational pair. Only positive rates require a strict test margin. A
layer of rate zero has one message and contributes no competing indices. -/
theorem achievable (r : Rates) (hn : 0 < n) (hr : r.Nonneg)
    (hP : (∫ i, ‖u.X i.2‖ ^ 2 ∂u.joint.dist) < (n : ℝ) * P)
    (hQ : (∫ i, ‖v.X i.2‖ ^ 2 ∂v.joint.dist) < (n : ℝ) * Q)
    (hδ : 0 < δ)
    (h₁ : ∀ s t, 0 < rate n r.s₁ r.t₁ r.t₂ s t →
      rate n r.s₁ r.t₁ r.t₂ s t + δ < u.output v a s t - v.residual a)
    (h₂ : ∀ s t, 0 < rate n r.s₂ r.t₂ r.t₁ s t →
      rate n r.s₂ r.t₂ r.t₁ s t + δ < v.output u b s t - u.residual b) :
    r.pair ∈ region a b P Q :=
  combine u v r hn hr hP hQ
    (receiverRisk_tendsto u v hr.s₁ hr.t₁ hr.t₂ hδ h₁)
    (receiverRisk_tendsto v u hr.s₂ hr.t₂ hr.t₁ hδ h₂)
    (decoder_bound u v r.s₂ hn hr.s₁ hr.t₁ hr.t₂)
    (decoder_bound v u r.s₁ hn hr.s₂ hr.t₂ hr.t₁)


/-- Rates feasible for nearby rows can be sent after losing at most
twice the row tolerance in nats per channel use for each sender. -/
theorem approximate_achievable {r : Rates} {z : Rows} {ε : ℝ}
    (x y : Channel.Input n) (hx : x.FiniteAlphabet) (hy : y.FiniteAlphabet)
    (hn : 0 < n) (hr : z.Allows r) (hc : Schedule.Close (Channel.rows a b x y) z ε)
    (hε : 0 < ε) (hP : x.power < P) (hQ : y.power < Q) :
    (max (r.pair.1 - 2*ε) 0, max (r.pair.2 - 2*ε) 0) ∈ region a b P Q := by
  obtain ⟨q, hq, hp, δ, hδ, h₁, h₂⟩ := strict_rates x y hx hy hn hr hc hε
  rw [← hp]
  exact achievable (x.sender hx.1 hx.2) (y.sender hy.1 hy.2) q hn hq
    (strict_power x hx hn hP) (strict_power y hy hn hQ) hδ h₁ h₂

end Letters.Packing
