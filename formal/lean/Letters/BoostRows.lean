import Letters.CombineChannel

/-! A common-rate split for the three phases after increasing both
power budgets by the same factor. The base phase has no private power
at sender two. This gives a larger c₂ increment there. -/

noncomputable section

namespace Letters.Boost

open Real Sharp Phases

def add (x y : Rows) : Rows :=
  ⟨x.a₁ + y.a₁, x.b₁ + y.b₁, x.c₁ + y.c₁, x.d₁ + y.d₁,
   x.a₂ + y.a₂, x.b₂ + y.b₂, x.c₂ + y.c₂, x.d₂ + y.d₂⟩

/-- Added common powers p and q, with the original output variances in
the denominators. -/
def increment (g P Q p q : ℝ) : Rows :=
  ⟨0, log (1 + p / B₁ g P Q), log (1 + g * q / B₁ g P Q),
   log (1 + (p + g * q) / B₁ g P Q),
   0, log (1 + q / B₂ g P Q), log (1 + g * p / B₂ g P Q),
   log (1 + (g * p + q) / B₂ g P Q)⟩

def increase (g P Q r : ℝ) : Rows :=
  increment g P Q (r * P) (r * Q)

def baseIncrease (g P Q r : ℝ) : Rows :=
  { increase g P Q r with c₂ := log (1 + g * (r * P) / (1 + g * P)) }

variable {g P Q r θ v : ℝ}

private theorem log_diff {x y : ℝ} (hy : 0 ≤ y) (hxy : y ≤ x) :
    log (1 + x) - log (1 + y) ≤ x - y := by
  have hx := hy.trans hxy
  rw [← log_div (by positivity) (by positivity)]
  refine (log_le_sub_one_of_pos (by positivity)).trans ?_
  rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]
  nlinarith only [mul_nonneg (sub_nonneg.mpr hxy) hy]

private theorem ratio_le (hg : 0 < g) (hP : 0 < P) (hr : 0 ≤ r) :
    g * (r * P) / (1 + g * P) ≤ r := by
  rw [div_le_iff₀ (by positivity)]
  linarith only [hr]

/-- At the increased powers the loss against the full log increment is
at most r/(gP) in doubled units. -/
theorem loss (hg : 0 < g) (hP : 0 < P) (hr : 0 ≤ r) :
    log (1 + r) - log (1 + g * (r * P) / (1 + g * P)) ≤ r / (g * P) := by
  refine (log_diff (by positivity) (ratio_le hg hP hr)).trans ?_
  calc
    _ = r / (1 + g * P) := by field_simp; ring
    _ ≤ _ := div_le_div_of_nonneg_left hr (by positivity) (by linarith)

/-- The difference between the two available c₂ increments is small
when the second power is small relative to the first. -/
theorem deficit (hg : 0 < g) (hP : 0 < P) (hQ : 0 ≤ Q) (hr : 0 ≤ r) :
    (baseIncrease g P Q r).c₂ - (increase g P Q r).c₂ ≤ r * Q / (g * P) := by
  simp only [baseIncrease, increase, increment, B₂]
  refine (log_diff (by positivity) (div_le_div_of_nonneg_left
    (by positivity) (by positivity) (le_add_of_nonneg_right hQ))).trans ?_
  calc
    _ = (g * (r * P) / (1 + g * P)) * Q / (1 + g * P + Q) := by field_simp; ring
    _ ≤ r * Q / (1 + g * P + Q) := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (ratio_le hg hP hr) hQ) (by positivity)
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)

/-- The added rate of sender two is large enough to offset the weighted
deficit of the reversed and marked phases. -/
theorem second_lower (hg : 0 < g) (hg1 : g ≤ 1) (hQ : 1 ≤ Q) (hP : Q ≤ P)
    (hr : 0 ≤ r) (hr1 : r ≤ 1) :
    g * (r * Q) / (6 * P) ≤ (increase g P Q r).c₁ := by
  have hq : 0 < Q := by linarith
  have hp := hq.trans_le hP
  have hgp := (mul_le_of_le_one_left hq.le hg1).trans hP
  have hB : 0 < B₁ g P Q := by unfold B₁; positivity
  have hB' : B₁ g P Q ≤ 3 * P := by unfold B₁; linarith
  let x := g * (r * Q) / B₁ g P Q
  have hx : 0 ≤ x := by unfold x; positivity
  have hx' : x ≤ 1 := by
    unfold x
    rw [div_le_iff₀ hB, one_mul]
    refine (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hq.le hr1) hg.le).trans ?_
    unfold B₁
    linarith
  calc
    _ ≤ x / 2 := by
      unfold x
      rw [div_div]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    _ ≤ 2 * x / (x + 2) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith only [hx, mul_le_mul_of_nonneg_right hx' hx]
    _ ≤ _ := le_log_one_add_of_nonneg hx

private theorem first_le_second (hg : 0 < g) (hg1 : g ≤ 1) (hP : 0 < P) (hQ : 0 ≤ Q)
    (hr : 0 ≤ r) : (increase g P Q r).c₁ ≤ (increase g P Q r).b₂ := by
  simp only [increase, increment, B₁, B₂]
  apply log_le_log (by positivity)
  apply add_le_add_right
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hg₂ : g ^ 2 ≤ 1 := by nlinarith
  have hb : g * (1 + g * P + Q) ≤ 1 + P + g * Q := by
    nlinarith only [hg1, mul_le_mul_of_nonneg_right hg₂ hP.le]
  linarith only [mul_le_mul_of_nonneg_right hb (show 0 ≤ r * Q by positivity)]

private theorem second_le_total (hg : 0 < g) (hg1 : g ≤ 1) (hP : 0 < P) (hQ : 0 ≤ Q)
    (hQP : Q ≤ P) (hr : 0 ≤ r) :
    (increase g P Q r).c₁ ≤ (baseIncrease g P Q r).c₂ := by
  simp only [baseIncrease, increase, increment, B₁]
  apply log_le_log (by positivity)
  apply add_le_add_right
  refine (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hQP hr) hg.le) (by positivity)).trans ?_
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (by linarith only [mul_le_of_le_one_left hP.le hg1, mul_nonneg hg.le hQ])

private theorem total_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hr : 0 ≤ r) :
    log (1 + r * x / (1 + x)) ≤ log (1 + r * y / (1 + y)) := by
  have hy := hx.trans hxy
  apply log_le_log (by positivity)
  apply add_le_add_right
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hxy hr]

private theorem total_d₁ (hg : 0 < g) (hg1 : g ≤ 1) (hP : 0 < P) (hQ : 0 ≤ Q)
    (hr : 0 ≤ r) : (baseIncrease g P Q r).c₂ ≤ (increase g P Q r).d₁ := by
  have hm := total_mono (x := g * P) (y := P + g * Q) (by positivity)
    ((mul_le_of_le_one_left hP.le hg1).trans (le_add_of_nonneg_right (by positivity))) hr
  simp only [baseIncrease, increase, increment, B₁]
  rw [show g * (r * P) = r * (g * P) by ring,
    show r * P + g * (r * Q) = r * (P + g * Q) by ring, add_assoc 1 P]
  exact hm

private theorem total_d₂ (hg : 0 < g) (hP : 0 < P) (hQ : 0 ≤ Q) (hr : 0 ≤ r) :
    (baseIncrease g P Q r).c₂ ≤ (increase g P Q r).d₂ := by
  have hm := total_mono (x := g * P) (y := g * P + Q) (by positivity)
    (le_add_of_nonneg_right hQ) hr
  simp only [baseIncrease, increase, increment, B₂]
  rw [show g * (r * P) = r * (g * P) by ring, ← mul_add, add_assoc 1 (g * P)]
  exact hm

private theorem combined (hg : 0 < g) (hP : 0 < P) (hQ : 0 ≤ Q) (hr : 0 ≤ r) :
    (increase g P Q r).d₁ ≤ (increase g P Q r).b₁ + (increase g P Q r).c₁ := by
  have hB : 0 < B₁ g P Q := by unfold B₁; positivity
  simp only [increase, increment]
  rw [← log_mul (by positivity) (by positivity), add_div]
  refine log_le_log (by positivity) ?_
  nlinarith only [show 0 ≤ (r * P / B₁ g P Q) * (g * (r * Q) / B₁ g P Q) by positivity]

/-- The extra c₂ available in the base phase suffices for the missing
part of the common rate of sender one. -/
theorem first_common (hg : 0 < g) (hg1 : g ≤ 1) (hQ : 1 ≤ Q) (hP : Q ≤ P)
    (hr : 0 ≤ r) (hr1 : r ≤ 1) (hs : Channel.Shares θ v)
    (hw : 1 - g ^ 2 / 8 ≤ 1 - (1 + v) * θ) :
    (baseIncrease g P Q r).c₂ - (increase g P Q r).c₁ ≤
      mix θ v (baseIncrease g P Q r).c₂ (increase g P Q r).c₂ (increase g P Q r).c₂ := by
  have hq : 0 ≤ Q := by linarith
  have hp : 0 < P := by linarith
  have hm : 0 ≤ (1 + v) * θ := by linarith only [hs.rev, hs.marked]
  have h₁ : (1 + v) * θ * ((baseIncrease g P Q r).c₂ - (increase g P Q r).c₂) ≤
      (increase g P Q r).c₁ := by
    calc
      _ ≤ (1 + v) * θ * (r * Q / (g * P)) :=
        mul_le_mul_of_nonneg_left (deficit hg hp hq hr) hm
      _ ≤ g ^ 2 / 8 * (r * Q / (g * P)) :=
        mul_le_mul_of_nonneg_right (by linarith only [hw]) (by positivity)
      _ = g * (r * Q) / (8 * P) := by field_simp
      _ ≤ g * (r * Q) / (6 * P) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
      _ ≤ _ := second_lower hg hg1 hQ hP hr hr1
  unfold mix
  linarith only [h₁]

/-- Add common messages only. The new common rates sum to the full
base-phase c₂ increment. -/
def split (g P Q r : ℝ) : Rates :=
  ⟨0, (baseIncrease g P Q r).c₂ - (increase g P Q r).c₁, 0, (increase g P Q r).c₁⟩

private def mixed (g P Q r θ v : ℝ) : Rows :=
  { increase g P Q r with
    c₂ :=
      mix θ v (baseIncrease g P Q r).c₂ (increase g P Q r).c₂ (increase g P Q r).c₂ }

private theorem split_allows (hg : 0 < g) (hg1 : g ≤ 1) (hQ : 1 ≤ Q) (hP : Q ≤ P)
    (hr : 0 ≤ r) (hr1 : r ≤ 1) (hs : Channel.Shares θ v)
    (hw : 1 - g ^ 2 / 8 ≤ 1 - (1 + v) * θ) :
    (mixed g P Q r θ v).Allows (split g P Q r) := by
  have hq : 0 ≤ Q := by linarith
  have hp : 0 < P := by linarith
  have h₁ := total_d₁ hg hg1 hp hq hr
  have h₂ := total_d₂ hg hp hq hr
  have ht := second_le_total hg hg1 hp hq hP hr
  have hh := combined hg hp hq hr
  have hn := (show 0 ≤ g * (r * Q) / (6 * P) by positivity).trans
    (second_lower hg hg1 hQ hP hr hr1)
  refine ⟨⟨le_rfl, sub_nonneg.mpr ht, le_rfl, hn⟩, le_rfl, ?_, ?_, ?_, le_rfl, ?_, ?_, ?_⟩
  · exact (zero_add _).trans_le (sub_le_iff_le_add.mpr (h₁.trans hh))
  · exact (zero_add _).le
  · simp only [mixed, split, zero_add, sub_add_cancel]
    exact h₁
  · exact (zero_add _).trans_le (first_le_second hg hg1 hp hq hr)
  · exact (zero_add _).trans_le (first_common hg hg1 hQ hP hr hr1 hs hw)
  · simp only [mixed, split, zero_add, add_sub_cancel]
    exact h₂

private theorem blend_add (g P Q r θ v : ℝ) (x y z : Rows) :
    Rows.blend θ v (add x (baseIncrease g P Q r)) (add y (increase g P Q r))
        (add z (increase g P Q r)) =
      add (Rows.blend θ v x y z) (mixed g P Q r θ v) := by
  simp only [Rows.blend, mixed, baseIncrease, add, mix]
  congr 1 <;> ring

def join (t u : Rates) : Rates :=
  ⟨t.s₁ + u.s₁, t.t₁ + u.t₁, t.s₂ + u.s₂, t.t₂ + u.t₂⟩

theorem allows_add {x y : Rows} {t u : Rates} (hx : x.Allows t) (hy : y.Allows u) :
    (add x y).Allows (join t u) := by
  refine ⟨⟨add_nonneg hx.nonneg.s₁ hy.nonneg.s₁, add_nonneg hx.nonneg.t₁ hy.nonneg.t₁,
    add_nonneg hx.nonneg.s₂ hy.nonneg.s₂, add_nonneg hx.nonneg.t₂ hy.nonneg.t₂⟩,
    add_le_add hx.a₁ hy.a₁, ?_, ?_, ?_, add_le_add hx.a₂ hy.a₂, ?_, ?_, ?_⟩
  all_goals simp only [add, join]
  · linarith only [hx.b₁, hy.b₁]
  · linarith only [hx.c₁, hy.c₁]
  · linarith only [hx.d₁, hy.d₁]
  · linarith only [hx.b₂, hy.b₂]
  · linarith only [hx.c₂, hy.c₂]
  · linarith only [hx.d₂, hy.d₂]

/-- A single split after time sharing achieves the desired extra rate.
The hypothesis on the old rows is also imposed only after time sharing. -/
theorem transfer {x y z : Rows} {t : Rates}
    (hg : 0 < g) (hg1 : g ≤ 1) (hQ : 1 ≤ Q) (hP : Q ≤ P)
    (hr : 0 ≤ r) (hr1 : r ≤ 1) (hs : Channel.Shares θ v)
    (hw : 1 - g ^ 2 / 8 ≤ 1 - (1 + v) * θ)
    (h : (Rows.blend θ v x y z).Allows t) :
    ∃ t' : Rates, (Rows.blend θ v (add x (baseIncrease g P Q r))
      (add y (increase g P Q r)) (add z (increase g P Q r))).Allows t' ∧
        t.sum + log (1 + g * (r * P) / (1 + g * P)) / 2 ≤ t'.sum := by
  rw [blend_add]
  refine ⟨join t (split g P Q r), allows_add h (split_allows hg hg1 hQ hP hr hr1 hs hw), ?_⟩
  apply le_of_eq
  simp only [Rates.sum, join, split, baseIncrease]
  ring

end Letters.Boost
