import Letters.Schedule
import Letters.Approximation
import Letters.MessageCounts
import Letters.SenderChannel

/-! A small reduction of each layer makes all occupied packing tests strict.
An unoccupied test requires no positive information bound. -/

noncomputable section

namespace Letters.Packing

open Channel Approximation

variable {n : ℕ} {a b ε : ℝ} {r : Rates} {z : Rows}

/-- A common positive margin is imposed only on tests with positive rate. -/
def Margin (u v : Sender n) (a s t d δ : ℝ) : Prop :=
  ∀ i j : Bool, 0 < rate n s t d i j →
    rate n s t d i j + δ < u.output v a i j - v.residual a

private def total (s t d : ℝ) (i j : Bool) :=
  match i, j with
  | true, true => s
  | false, true => s + t
  | true, false => s + d
  | false, false => s + t + d

private theorem clipped_total {s t d s' t' d' : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hd : 0 ≤ d) (hε : 0 ≤ ε)
    (hs' : s' ≤ clip ε s) (ht' : t' ≤ clip ε t) (hd' : d' ≤ clip ε d)
    (i j : Bool) :
    total s' t' d' i j ≤ clip ε (total s t d i j) := by
  cases i <;> cases j
  · exact (add_le_add (add_le_add hs' ht') hd').trans
      ((add_le_add_left (clip_add hε hs ht) _).trans (clip_add hε (add_nonneg hs ht) hd))
  · exact (add_le_add hs' ht').trans (clip_add hε hs ht)
  · exact (add_le_add hs' hd').trans (clip_add hε hs hd)
  · exact hs'

private theorem positive_rate {s t d m : ℝ} {i j : Bool} (hn : 0 < n)
    (hc : total s t d i j ≤ clip (2 * ε) m)
    (hr : 0 < rate n s t d i j) : total s t d i j + 2 * ε ≤ m := by
  change 0 < (n : ℝ) * total s t d i j / 2 at hr
  have hn' : 0 < (n : ℝ) := by positivity
  have hh : 0 < (n : ℝ) * total s t d i j := by linarith only [hr]
  have ht := pos_of_mul_pos_right hh hn'.le
  have hp := ht.trans_le hc
  unfold clip at hp hc
  have hm := (lt_max_iff.mp hp).resolve_right (lt_irrefl _)
  rw [max_eq_left hm.le] at hc
  linarith

private theorem strict_test (x y : Input n) (hx : x.FiniteAlphabet) (hy : y.FiniteAlphabet)
    {s t d s' t' d' : ℝ} (hn : 0 < n) (hε : 0 < ε)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hd : 0 ≤ d)
    (hs' : s' ≤ clip (2 * ε) s) (ht' : t' ≤ clip (2 * ε) t) (hd' : d' ≤ clip (2 * ε) d)
    (hr : ∀ i j, total s t d i j < row a x y i j + ε) :
    Margin (x.sender hx.1 hx.2) (y.sender hy.1 hy.2) a s' t' d' (n * ε / 2) := by
  intro i j h
  have he := positive_rate hn
    (clipped_total hs ht hd (by positivity) hs' ht' hd' i j) h
  have hl : total s' t' d' i j + ε < row a x y i j := by linarith only [he, hr i j]
  have hn' : 0 < (n : ℝ) := by positivity
  rw [sender_output, sender_residual a x]
  change (n : ℝ) * total s' t' d' i j / 2 + _ < _
  rw [row] at hl
  field_simp at hl ⊢
  linarith only [hl]

private theorem approx_test {x y t : ℝ} (h : x ≤ y) (hc : |t - y| < ε) : x < t + ε := by
  linarith only [h, (abs_lt.mp hc).1]

/-- Every further reduction of the clipped layers keeps the common
packing margin, including when a whole common layer disappears. -/
theorem margins (x y : Input n) (hx : x.FiniteAlphabet) (hy : y.FiniteAlphabet)
    (hn : 0 < n) (hr : z.Allows r) (hc : Schedule.Close (rows a b x y) z ε)
    (hε : 0 < ε) {q : Rates} (hs₁ : q.s₁ ≤ clip (2*ε) r.s₁)
    (ht₁ : q.t₁ ≤ clip (2*ε) r.t₁) (hs₂ : q.s₂ ≤ clip (2*ε) r.s₂)
    (ht₂ : q.t₂ ≤ clip (2*ε) r.t₂) :
    Margin (x.sender hx.1 hx.2) (y.sender hy.1 hy.2) a q.s₁ q.t₁ q.t₂ (n * ε / 2) ∧
    Margin (y.sender hy.1 hy.2) (x.sender hx.1 hx.2) b q.s₂ q.t₂ q.t₁ (n * ε / 2) := by
  constructor
  · refine strict_test x y hx hy hn hε hr.nonneg.s₁ hr.nonneg.t₁ hr.nonneg.t₂
      hs₁ ht₁ ht₂ ?_
    intro i j
    cases i <;> cases j
    · exact approx_test hr.d₁ hc.d₁
    · exact approx_test hr.b₁ hc.b₁
    · exact approx_test hr.c₁ hc.c₁
    · exact approx_test hr.a₁ hc.a₁
  · refine strict_test y x hy hx hn hε hr.nonneg.s₂ hr.nonneg.t₂ hr.nonneg.t₁
      hs₂ ht₂ ht₁ ?_
    intro i j
    cases i <;> cases j
    · exact approx_test hr.d₂ hc.d₂
    · exact approx_test hr.b₂ hc.b₂
    · exact approx_test hr.c₂ hc.c₂
    · exact approx_test hr.a₂ hc.a₂

private theorem layers (s t ε : ℝ) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a ≤ clip (2*ε) s ∧ b ≤ clip (2*ε) t ∧
      (a+b)/2 = max ((s+t)/2 - 2*ε) 0 := by
  let R := 2 * max ((s+t)/2 - 2*ε) 0
  have hR : 0 ≤ R := by unfold R; positivity
  have h : R ≤ clip (2*ε) s + clip (2*ε) t := by
    unfold R
    rw [mul_max_of_nonneg _ _ (by norm_num : 0 ≤ (2:ℝ)), mul_zero]
    refine max_le ?_ (add_nonneg (clip_nonneg _ _) (clip_nonneg _ _))
    exact (show 2 * ((s+t)/2 - 2*ε) = (s - 2*ε) + (t - 2*ε) by ring).trans_le
      (add_le_add (le_max_left _ _) (le_max_left _ _))
  let a := min (clip (2*ε) s) R
  refine ⟨a, R - a, le_min (clip_nonneg _ _) hR, sub_nonneg.mpr (min_le_right _ _),
    min_le_left _ _, ?_, ?_⟩
  · rw [sub_le_comm]
    exact le_min (sub_le_iff_le_add.mpr h) (sub_le_self _ (clip_nonneg _ _))
  · unfold R
    ring

/-- Each ordinary rate loses exactly `2 * ε` until it reaches zero.
The two tests use the same positive margin in total nats per block. -/
theorem strict_rates (x y : Input n) (hx : x.FiniteAlphabet) (hy : y.FiniteAlphabet)
    (hn : 0 < n) (hr : z.Allows r) (hc : Schedule.Close (rows a b x y) z ε)
    (hε : 0 < ε) :
    ∃ q : Rates, q.Nonneg ∧
      q.pair = (max (r.pair.1 - 2*ε) 0, max (r.pair.2 - 2*ε) 0) ∧
      ∃ δ > 0, Margin (x.sender hx.1 hx.2) (y.sender hy.1 hy.2) a q.s₁ q.t₁ q.t₂ δ ∧
        Margin (y.sender hy.1 hy.2) (x.sender hx.1 hx.2) b q.s₂ q.t₂ q.t₁ δ := by
  obtain ⟨s₁, t₁, hs₁, ht₁, hs₁', ht₁', h₁⟩ := layers r.s₁ r.t₁ ε
  obtain ⟨s₂, t₂, hs₂, ht₂, hs₂', ht₂', h₂⟩ := layers r.s₂ r.t₂ ε
  let q : Rates := ⟨s₁, t₁, s₂, t₂⟩
  exact ⟨q, ⟨hs₁, ht₁, hs₂, ht₂⟩, Prod.ext h₁ h₂, n * ε / 2, by positivity,
    margins x y hx hy hn hr hc hε (q := q) hs₁' ht₁' hs₂' ht₂'⟩

open MeasureTheory

/-- The expected energy under the packing law is strictly below the
block budget whenever the underlying channel input has power slack. -/
theorem strict_power (x : Input n) (hx : x.FiniteAlphabet)
    (hn : 0 < n) {P : ℝ} (hP : x.power < P) :
    let u := x.sender hx.1 hx.2
    (∫ i, ‖u.X i.2‖ ^ 2 ∂u.joint.dist) < (n : ℝ) * P := by
  let u := x.sender hx.1 hx.2
  have he : (∫ i, ‖u.X i.2‖ ^ 2 ∂u.joint.dist) =
      ∑ i, u.marginal.prob i * ‖u.X i‖ ^ 2 := by
    rw [Entropy.Law.integral_dist]
    simp only [smul_eq_mul, Sender.marginal, Sender.joint, Fintype.sum_prod_type, Finset.sum_mul]
    rw [Finset.sum_comm]
  change (∫ i, ‖u.X i.2‖ ^ 2 ∂u.joint.dist) < _
  rw [he, mul_comm, ← div_lt_iff₀ (by positivity : 0 < (n : ℝ))]
  exact (sender_power x hx.1 hx.2).trans_lt hP

end Letters.Packing

