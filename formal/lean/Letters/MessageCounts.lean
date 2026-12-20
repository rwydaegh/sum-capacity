import Letters.Channel

/-! Rounding the four layer sizes in the Han–Kobayashi code.
The target split uses doubled nats per channel use. Tests use ordinary
nats per block, and a codeword consists of m blocks of length n. -/

noncomputable section

namespace Letters.Packing

open Real Filter
open scoped Topology

/-- Number of indices for a layer whose doubled target rate is r. -/
def size (m n : ℕ) (r : ℝ) : ℕ := ⌊exp ((m : ℝ) * n * r / 2)⌋₊

/-- Per-block rate for the test. The flags indicate which common indices
agree with the transmitted ones. -/
def rate (n : ℕ) (s t d : ℝ) (keepOwn keepOther : Bool) : ℝ :=
  (n : ℝ) * (match keepOwn, keepOther with
    | true, true => s
    | false, true => s + t
    | true, false => s + d
    | false, false => s + t + d) / 2

/-- Count incorrect own pairs together with a proposed other common
index. An incorrect own common index allows every private index. -/
def count (C P D : Type) [Fintype C] [Fintype P] [Fintype D]
    (keepOwn keepOther : Bool) : ℕ :=
  match keepOwn, keepOther with
  | true, true => Fintype.card P - 1
  | false, true => (Fintype.card C - 1) * Fintype.card P
  | true, false => (Fintype.card P - 1) * (Fintype.card D - 1)
  | false, false => (Fintype.card C - 1) * Fintype.card P * (Fintype.card D - 1)

theorem size_pos (m n : ℕ) {r : ℝ} (hr : 0 ≤ r) : 0 < size m n r :=
  Nat.floor_pos.mpr (one_le_exp_iff.mpr (by positivity))

theorem size_zero (m n : ℕ) : size m n 0 = 1 := by simp [size]

theorem size_le (m n : ℕ) (r : ℝ) :
    (size m n r : ℝ) ≤ exp ((m : ℝ) * n * r / 2) :=
  Nat.floor_le (exp_pos _).le

variable {m n : ℕ} {s t d r δ : ℝ}

theorem size_nonempty (m n : ℕ) (hr : 0 ≤ r) : Nonempty (Fin (size m n r)) :=
  Fin.pos_iff_nonempty.mp (size_pos m n hr)

/-- The rounding loss is at most log 2 nats, even for a layer whose
unrounded size is less than two. -/
theorem log_size_bounds (m n : ℕ) (hr : 0 ≤ r) :
    (m : ℝ) * n * r / 2 - log 2 ≤ log (size m n r) ∧
    log (size m n r) ≤ (m : ℝ) * n * r / 2 := by
  have hp : (1 : ℝ) ≤ size m n r := by exact_mod_cast size_pos m n hr
  have hp' := zero_lt_one.trans_le hp
  have h : exp ((m : ℝ) * n * r / 2) ≤ 2 * size m n r := by
    have hu : exp ((m : ℝ) * n * r / 2) < size m n r + (1 : ℝ) := Nat.lt_floor_add_one _
    linarith
  have hl := log_le_log (exp_pos _) h
  have hu := log_le_log hp' (size_le m n r)
  rw [log_exp, log_mul (by norm_num) hp'.ne'] at hl
  rw [log_exp] at hu
  exact ⟨by linarith, hu⟩

theorem normalized_bounds (hm : 0 < m) (hn : 0 < n) (hr : 0 ≤ r) :
    r / 2 - log 2 / ((m * n : ℕ) : ℝ) ≤ log (size m n r) / ((m * n : ℕ) : ℝ) ∧
    log (size m n r) / ((m * n : ℕ) : ℝ) ≤ r / 2 := by
  obtain ⟨hl, hu⟩ := log_size_bounds m n hr
  have hmn : 0 < (m : ℝ) * n := by positivity
  rw [Nat.cast_mul, le_div_iff₀ hmn, sub_mul, div_mul_cancel₀ _ hmn.ne', div_le_iff₀ hmn]
  constructor <;> linarith

theorem tendsto_size_rate (hn : 0 < n) (hr : 0 ≤ r) :
    Tendsto (fun m => log (size m n r) / ((m * n : ℕ) : ℝ)) atTop (𝓝 (r / 2)) := by
  have hmn : Tendsto (fun m : ℕ => ((m * n : ℕ) : ℝ)) atTop atTop := by
    simpa only [Nat.cast_mul] using
      (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const (by positivity : 0 < (n : ℝ))
  have hl : Tendsto (fun m => r / 2 - log 2 / ((m * n : ℕ) : ℝ)) atTop (𝓝 (r / 2)) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := r / 2)).sub
      ((tendsto_const_nhds (x := log 2)).div_atTop hmn)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with m hm using (normalized_bounds hm hn hr).1
  · filter_upwards [eventually_gt_atTop 0] with m hm using (normalized_bounds hm hn hr).2

/-- Each user sends a pair of indices, with the common layer first. -/
theorem tendsto_message_rate (hn : 0 < n) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    Tendsto (fun m => log (Fintype.card (Fin (size m n t) × Fin (size m n s))) /
      ((m * n : ℕ) : ℝ)) atTop (𝓝 ((s + t) / 2)) := by
  rw [add_comm s t, add_div]
  refine ((tendsto_size_rate hn ht).add (tendsto_size_rate hn hs)).congr' ?_
  filter_upwards with m
  have hp : (size m n t : ℝ) ≠ 0 := by exact_mod_cast (size_pos m n ht).ne'
  have hq : (size m n s : ℝ) ≠ 0 := by exact_mod_cast (size_pos m n hs).ne'
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.cast_mul (size m n t),
    log_mul hp hq, add_div]

theorem tendsto_pair {r : Rates} (hn : 0 < n) (h : r.Nonneg) :
    Tendsto (fun m =>
      (log (Fintype.card (Fin (size m n r.t₁) × Fin (size m n r.s₁))) / ((m * n : ℕ) : ℝ),
       log (Fintype.card (Fin (size m n r.t₂) × Fin (size m n r.s₂))) / ((m * n : ℕ) : ℝ)))
      atTop (𝓝 r.pair) :=
  (tendsto_message_rate hn h.s₁ h.t₁).prodMk_nhds (tendsto_message_rate hn h.s₂ h.t₂)

theorem rate_nonneg (hs : 0 ≤ s) (ht : 0 ≤ t) (hd : 0 ≤ d) (n : ℕ) (u v : Bool) :
    0 ≤ rate n s t d u v := by
  cases u <;> cases v <;> simp only [rate] <;> positivity

/-- Every omitted zero-rate test has an empty set of wrong candidates.
The converse need not hold, since even a positive rate can round to one index. -/
theorem count_zero (hn : 0 < n) (hs : 0 ≤ s) (ht : 0 ≤ t) (hd : 0 ≤ d)
    (m : ℕ) {u v : Bool} (h : rate n s t d u v = 0) :
    count (Fin (size m n t)) (Fin (size m n s)) (Fin (size m n d)) u v = 0 := by
  have hnp : (n : ℝ) ≠ 0 := by positivity
  cases u <;> cases v <;>
    simp only [rate, div_eq_zero_iff, mul_eq_zero, hnp, false_or,
      two_ne_zero, or_false] at h
  · simp [count, show t = 0 by linarith, size_zero]
  · simp [count, show t = 0 by linarith, size_zero]
  · simp [count, show s = 0 by linarith, size_zero]
  · simp [count, h, size_zero]

private theorem wrong_size_le (m n : ℕ) (hr : 0 ≤ r) :
    ((size m n r - 1 : ℕ) : ℝ) ≤ exp ((m : ℝ) * n * r / 2) := by
  rw [Nat.cast_sub (size_pos m n hr)]
  exact (sub_le_self _ (Nat.cast_nonneg _)).trans (size_le m n r)

theorem count_le (hs : 0 ≤ s) (ht : 0 ≤ t) (hd : 0 ≤ d) (m n : ℕ) (u v : Bool) :
    (count (Fin (size m n t)) (Fin (size m n s)) (Fin (size m n d)) u v : ℝ) ≤
      exp (m * rate n s t d u v) := by
  have hp := wrong_size_le m n hs
  have hc := wrong_size_le m n ht
  have ho := wrong_size_le m n hd
  have hw := mul_le_mul hc (size_le m n s) (Nat.cast_nonneg _) (exp_pos _).le
  cases u <;> cases v <;> simp only [count, Fintype.card_fin, Nat.cast_mul, rate]
  · refine (mul_le_mul hw ho (Nat.cast_nonneg _) (by positivity)).trans_eq ?_
    rw [← exp_add, ← exp_add]
    ring_nf
  · refine hw.trans_eq ?_
    rw [← exp_add]
    ring_nf
  · refine (mul_le_mul hp ho (Nat.cast_nonneg _) (exp_pos _).le).trans_eq ?_
    rw [← exp_add]
    ring_nf
  · exact hp.trans_eq (by ring_nf)

private theorem exp_cancel {c r : ℝ} (m : ℕ) (δ : ℝ) (hc : c ≤ exp (m * r)) :
    c * exp (-(m : ℝ) * (r + δ)) ≤ exp (-(m : ℝ) * δ) := by
  refine (mul_le_mul_of_nonneg_right hc (exp_pos _).le).trans_eq ?_
  rw [← exp_add]
  ring_nf

/-- The exponential tail for one candidate pays for all candidates in
the same class. The bound is uniform over the four tests. -/
theorem count_exp_le (hs : 0 ≤ s) (ht : 0 ≤ t) (hd : 0 ≤ d) (m n : ℕ) (δ : ℝ) (u v : Bool) :
    (count (Fin (size m n t)) (Fin (size m n s)) (Fin (size m n d)) u v : ℝ) *
      exp (-(m : ℝ) * (rate n s t d u v + δ)) ≤ exp (-(m : ℝ) * δ) :=
  exp_cancel m δ (count_le hs ht hd m n u v)

theorem sum_false_le {C P D : Type} [Fintype C] [Fintype P] [Fintype D]
    (m : ℕ) (rate : Bool → Bool → ℝ) (δ : ℝ)
    (hc : ∀ s t, (count C P D s t : ℝ) ≤ exp (m * rate s t)) :
    (∑ s, ∑ t, (count C P D s t : ℝ) * exp (-(m : ℝ) * (rate s t + δ))) ≤
      4 * exp (-(m : ℝ) * δ) := by
  calc
    _ ≤ ∑ _s : Bool, ∑ _t : Bool, exp (-(m : ℝ) * δ) :=
      Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => exp_cancel m δ (hc u v)
    _ = _ := by simp only [Fintype.sum_bool]; ring

theorem sum_count_exp_le (hs : 0 ≤ s) (ht : 0 ≤ t) (hd : 0 ≤ d) (m n : ℕ) (δ : ℝ) :
    (∑ u, ∑ v, (count (Fin (size m n t)) (Fin (size m n s)) (Fin (size m n d)) u v : ℝ) *
      exp (-(m : ℝ) * (rate n s t d u v + δ))) ≤ 4 * exp (-(m : ℝ) * δ) :=
  sum_false_le m (rate n s t d) δ (count_le hs ht hd m n)

theorem tendsto_sum_count_exp (hs : 0 ≤ s) (ht : 0 ≤ t) (hd : 0 ≤ d) (n : ℕ) (hδ : 0 < δ) :
    Tendsto (fun m => ∑ u, ∑ v,
      (count (Fin (size m n t)) (Fin (size m n s)) (Fin (size m n d)) u v : ℝ) *
      exp (-(m : ℝ) * (rate n s t d u v + δ))) atTop (𝓝 0) := by
  have he : Tendsto (fun m : ℕ => 4 * exp (-(m : ℝ) * δ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, neg_mul, mul_zero] using
      (tendsto_exp_neg_atTop_nhds_zero.comp
        ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const hδ)).const_mul 4
  exact squeeze_zero (fun m => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => by positivity) (fun m => sum_count_exp_le hs ht hd m n δ) he

end Letters.Packing
