import Letters.CodeFano

/-! Extract a single code for the two pilot observations. Its length
can depend on the channel. The bound on the decoder loss does not
require nonzero powers or a sign restriction on either cross gain. -/
noncomputable section

namespace Letters.Pilot

open Operational

variable {a b P Q t : ℝ} {z : ℝ × ℝ}

/-- The affine bound on the private letter gives a uniform bound on the
actual rate of a code with error at most one half. This controls the
product of rate and error in Fano's inequality. -/
private theorem pilot_fano {n : ℕ} (u v : User n) (a : ℝ) (hn : 0 < n)
    (hu : u.energy P) {K δ : ℝ} (hK : P ≤ K) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1/2)
    (he : u.error v a ≤ δ) (hl : 1 / (n : ℝ) ≤ δ) (ht : δ * (6 + 4*K) ≤ t) :
    2 * u.rate ≤ 2 * (u.messageInfo v a / (n : ℝ)) + t := by
  have hb := Channel.b_le a u.input v.input hn
  rw [u.row_eq v a false true] at hb
  have hf := u.fano v a hn
  have hp := (u.power_le hn hu).trans hK
  have hrate : u.rate ≤ 2 + 2*K := by
    have hm := mul_le_mul_of_nonneg_left (sub_le_sub_left (he.trans hδ') 1) u.rate_nonneg
    linarith only [hm, hf, hb, hp, hl.trans hδ']
  have hm := mul_le_mul_of_nonneg_left he u.rate_nonneg
  have hr := mul_le_mul_of_nonneg_right hrate hδ
  rw [u.information_per_use v a hn]
  linarith only [hf, hm, hr, hl, ht]

/-- The selected code simultaneously approximates both target rates and
the two information bounds in doubled units. It may be taken arbitrarily
long, with joint error at most the prescribed tolerance. -/
theorem exists_code_after (hz : z ∈ region a b P Q) (ht : 0 < t) (N : ℕ) :
    ∃ n : ℕ, 0 < n ∧ N ≤ n ∧ ∃ u v : User n, u.energy P ∧ v.energy Q ∧
      error a b u v ≤ t ∧ z.1 - t ≤ u.rate ∧ z.2 - t ≤ v.rate ∧
      2 * u.rate ≤ 2 * (u.messageInfo v a / (n : ℝ)) + t ∧
      2 * v.rate ≤ 2 * (v.messageInfo u b / (n : ℝ)) + t := by
  let K := |P| + |Q|
  have hK : 0 ≤ K := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hc : 0 < 6 + 4*K := by positivity
  let δ := min (1/2) (min t (t / (6 + 4*K)))
  have hδ : 0 < δ := by unfold δ; positivity
  have hh : δ ≤ 1/2 := min_le_left _ _
  have hs : δ ≤ t := (min_le_right _ _).trans (min_le_left _ _)
  have hf : δ * (6 + 4*K) ≤ t :=
    (le_div_iff₀ hc).mp ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨M, hM⟩ := exists_nat_one_div_lt hδ
  obtain ⟨n, hn, hN, u, v, hu, hv, h₁, h₂, he⟩ := hz.2.2 δ hδ (max N (M+1))
  have hl : 1 / (n : ℝ) ≤ δ :=
    (one_div_le_one_div_of_le (by positivity) (show (M : ℝ) + 1 ≤ n by
      exact_mod_cast (max_le_iff.mp hN).2)).trans hM.le
  refine ⟨n, hn, (max_le_iff.mp hN).1, u, v, hu, hv, he.trans hs,
    (sub_le_sub_left hs _).trans h₁, (sub_le_sub_left hs _).trans h₂, ?_, ?_⟩
  · exact pilot_fano u v a hn hu ((le_abs_self P).trans (le_add_of_nonneg_right (abs_nonneg Q)))
      hδ.le hh ((first_le_error u v a b).trans he) hl hf
  · exact pilot_fano v u b hn hv ((le_abs_self Q).trans (le_add_of_nonneg_left (abs_nonneg P)))
      hδ.le hh ((second_le_error u v a b).trans he) hl hf

/-- A pair of finite users to which the pilot split can be applied. -/
theorem exists_code (hz : z ∈ region a b P Q) (ht : 0 < t) :
    ∃ n : ℕ, 0 < n ∧ ∃ u v : User n, u.energy P ∧ v.energy Q ∧
      z.1 - t ≤ u.rate ∧ z.2 - t ≤ v.rate ∧
      2 * u.rate ≤ 2 * (u.messageInfo v a / (n : ℝ)) + t ∧
      2 * v.rate ≤ 2 * (v.messageInfo u b / (n : ℝ)) + t := by
  obtain ⟨n, hn, _, u, v, hu, hv, _, h⟩ := exists_code_after hz ht 0
  exact ⟨n, hn, u, v, hu, hv, h⟩

end Letters.Pilot
