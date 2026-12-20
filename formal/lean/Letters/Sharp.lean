import Mathlib.Topology.Order.IntermediateValue
import Letters.Price
import Letters.Phases

/-! Scalar Gaussian phase estimates for the uniform gap bound. The inputs here
are real powers. Identifying the logarithms with entropy rows, and achieving the
common corner, are separate from these scalar calculations. -/

noncomputable section

namespace Letters.Sharp

open Price Phases Real

def B₁ (g P Q : ℝ) := 1 + P + g * Q
def B₂ (g P Q : ℝ) := 1 + g * P + Q
def V (g p : ℝ) := log ((1 + p) / (1 + g * p))
def ε (g : ℝ) := g ^ 5 / 6
def u (g Q : ℝ) := ε g * Q
def t₀ (g P Q : ℝ) := log (B₂ g P Q / B₁ g P Q) + V g P
def tR (g P Q : ℝ) := log (B₂ g P Q / B₁ g P Q) - V g (g * Q)
def zR (g P Q : ℝ) := log ((1 + g * P + g * Q) / B₁ g P Q)
def tA (g P Q : ℝ) := log (B₂ g P Q / B₁ g P Q) + V g (u g Q)
def zA (g P Q : ℝ) := log ((1 + u g Q + g * Q) / (1 + g * u g Q)) +
  log ((1 + g * P) / B₁ g P Q)

variable {g p P Q : ℝ}

theorem V_loss_eq (hg : 0 < g) (hp : 0 ≤ p) :
    L g - V g p = log (1 + A g / (1 + p)) := by
  unfold L V A
  rw [← log_inv, ← log_div (by positivity : g⁻¹ ≠ 0) (by positivity)]
  congr 1
  field_simp
  ring

theorem V_loss (hg : 0 < g) (hg1 : g < 1) (hp : 0 ≤ p) :
    0 ≤ L g - V g p ∧ L g - V g p ≤ A g / (1 + p) := by
  rw [V_loss_eq hg hp]
  have ha := A_pos hg hg1
  constructor
  · exact log_nonneg (le_add_of_nonneg_right (by positivity))
  · simpa only [add_sub_cancel_left] using
      log_le_sub_one_of_pos (by positivity : 0 < 1 + A g / (1 + p))

theorem t₀_bounds (hg : 0 < g) (hg1 : g < 1) (hp : 0 ≤ P) (hq : 0 < Q) :
    0 < t₀ g P Q ∧ t₀ g P Q ≤ Q / (1 + g * P) := by
  have he : t₀ g P Q = log (1 + Q / (1 + g * P)) - log (1 + g * Q / (1 + P)) := by
    unfold t₀ V B₁ B₂
    rw [← log_mul (by positivity) (by positivity), ← log_div (by positivity) (by positivity)]
    congr 1
    field_simp
  rw [he]
  constructor
  · apply sub_pos.mpr
    apply log_lt_log (by positivity)
    apply add_lt_add_right
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have h := mul_pos (sub_pos.mpr hg1) (show 0 < Q * (1 + (1 + g) * P) by positivity)
    linarith
  · have h := log_le_sub_one_of_pos (show 0 < 1 + Q / (1 + g * P) by positivity)
    have h' := log_nonneg (show 1 ≤ 1 + g * Q / (1 + P) from
      le_add_of_nonneg_right (by positivity))
    linarith

theorem ε_bounds (hg : 0 < g) (hg1 : g < 1) : 0 < ε g ∧ ε g ≤ g := by
  have h := pow_le_one₀ hg.le hg1.le (n := 4)
  unfold ε
  constructor
  · positivity
  · nlinarith [mul_le_mul_of_nonneg_left h hg.le]

theorem threshold (hg : 0 < g) (hq : 6 / g ^ 6 ≤ Q) :
    0 < Q ∧ 1 ≤ g * u g Q := by
  refine ⟨lt_of_lt_of_le (by positivity) hq, ?_⟩
  unfold u ε
  rw [div_le_iff₀ (by positivity)] at hq
  linarith

private theorem log_ratio (hg : 0 < g) (hg1 : g < 1) (hq : 0 ≤ Q) (hp : Q ≤ P) :
    log (B₂ g P Q / B₁ g P Q) ≤ 0 := by
  have hP := hq.trans hp
  unfold B₁ B₂
  apply log_nonpos (by positivity)
  rw [div_le_one (by positivity)]
  linarith [mul_nonneg (sub_nonneg.mpr hg1.le) (sub_nonneg.mpr hp)]

theorem V_half (hg : 0 < g) (hg1 : g < 1) (hp : 0 ≤ p) (hgp : 1 ≤ g * p) :
    L g / 2 ≤ V g p := by
  have hp1 : 1 ≤ p := hgp.trans (mul_le_of_le_one_left hp hg1.le)
  have he : 1 ≤ g * p ^ 2 := by
    rw [sq, ← mul_assoc]
    exact one_le_mul_of_one_le_of_one_le hgp hp1
  have h : (1 + g * p) ^ 2 ≤ g * (1 + p) ^ 2 := by
    linarith [mul_nonneg (sub_nonneg.mpr hg1.le) (sub_nonneg.mpr he)]
  have hh := log_le_log (by positivity) h
  rw [log_mul hg.ne' (by positivity), log_pow, log_pow] at hh
  unfold L V
  rw [log_div (by positivity) (by positivity)]
  norm_num at hh
  linarith

theorem tR_bound (hg : 0 < g) (hg1 : g < 1) (hq : 6 / g ^ 6 ≤ Q) (hp : Q ≤ P) :
    tR g P Q ≤ -L g / 2 := by
  obtain ⟨hQ, hu⟩ := threshold hg hq
  have hu' := mul_le_mul_of_nonneg_right (ε_bounds hg hg1).2 hQ.le
  have h := V_half hg hg1 (mul_pos hg hQ).le (hu.trans (mul_le_mul_of_nonneg_left hu' hg.le))
  unfold tR
  linarith only [log_ratio hg hg1 hQ.le hp, h]

theorem zR_bounds (hg : 0 < g) (hg1 : g < 1) (hq : 0 ≤ Q) (hp : 0 < P) :
    -L g ≤ zR g P Q ∧ zR g P Q < 0 := by
  unfold L zR B₁
  rw [neg_neg]
  constructor
  · apply log_le_log hg
    rw [le_div_iff₀ (by positivity)]
    linarith [mul_nonneg (sub_nonneg.mpr hg1.le) (mul_nonneg hg.le hq)]
  · apply log_neg (by positivity)
    rw [div_lt_one (by positivity)]
    linarith [mul_lt_of_lt_one_left hp hg1]

theorem tA_bound (hg : 0 < g) (hg1 : g < 1) (hq : 0 ≤ Q) (hp : Q ≤ P) :
    tA g P Q ≤ L g := by
  have hu : 0 ≤ u g Q := mul_nonneg (ε_bounds hg hg1).1.le hq
  unfold tA
  linarith only [log_ratio hg hg1 hq hp, (V_loss hg hg1 hu).1]

theorem zA_bound (hg : 0 < g) (hg1 : g < 1) (hq : 6 / g ^ 6 ≤ Q) (hp : Q ≤ P) :
    4 * L g ≤ zA g P Q := by
  obtain ⟨hQ, hu⟩ := threshold hg hq
  have hP := hQ.trans_le hp
  have he := (ε_bounds hg hg1).1
  have hu' : 0 < u g Q := mul_pos he hQ
  have ha : 1 / (2 * ε g) ≤ (1 + u g Q + g * Q) / (1 + g * u g Q) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hm : ε g * Q = u g Q := rfl
    have hh : g * u g Q = g * Q * ε g := by rw [← hm]; ring
    linarith only [hu, hh, mul_pos he (add_pos one_pos hu')]
  have hb : g / 3 ≤ (1 + g * P) / B₁ g P Q := by
    unfold B₁
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h : g * Q ≤ P := (mul_le_of_le_one_left hQ.le hg1.le).trans hp
    linarith [mul_le_mul_of_nonneg_left h hg.le, mul_pos hg hP]
  have heq : 1 / (2 * ε g) * (g / 3) = (g ^ 4)⁻¹ := by
    unfold ε
    field_simp
    ring
  have h := mul_le_mul ha hb (by positivity) (by positivity)
  rw [heq] at h
  have hl := log_le_log (by positivity) h
  rw [log_inv, log_pow, log_mul (by positivity) (div_pos (by positivity)
    (show 0 < B₁ g P Q by unfold B₁; positivity)).ne'] at hl
  norm_num at hl
  unfold zA L
  linarith only [hl]

/-! The two-phase refinement varies the private power continuously, keeping
the total powers fixed. The threshold differs from the preliminary one. -/
namespace Two

def ε (g : ℝ) := g ^ 3 / 72
def t (g P Q x : ℝ) := log (B₂ g P Q / B₁ g P Q) + V g x
def z (g P Q x : ℝ) := log ((1 + x + g * Q) / (1 + g * x)) +
  log ((1 + g * P) / B₁ g P Q)
def cross (g P Q x : ℝ) := -tR g P Q * z g P Q x + zR g P Q * t g P Q x

variable {x : ℝ}

theorem ε_bounds (hg : 0 < g) (hg1 : g < 1) : 0 < ε g ∧ ε g ≤ 1 / 2 := by
  unfold ε
  exact ⟨by positivity, by linarith [pow_le_one₀ hg.le hg1.le (n := 3)]⟩

theorem threshold (hg : 0 < g) (hg1 : g < 1) (hq : 72 / g ^ 4 ≤ Q) (hp : Q ≤ P) :
    0 < Q ∧ 2 ≤ g ^ 2 * Q ∧ 1 ≤ g * (ε g * P) ∧ 1 ≤ P := by
  have hQ : 0 < Q := lt_of_lt_of_le (by positivity) hq
  have hP := hQ.trans_le hp
  have h := (div_le_iff₀ (by positivity)).mp hq
  have h' := (div_le_iff₀ (by positivity)).mp (hq.trans hp)
  have he : 1 ≤ g * (ε g * P) := by unfold ε; linarith
  have h2 : 2 ≤ g ^ 2 * Q := by
    have hh := mul_le_mul_of_nonneg_right (pow_le_one₀ hg.le hg1.le (n := 2))
      (show 0 ≤ g ^ 2 * Q by positivity)
    linarith
  refine ⟨hQ, h2, he, ?_⟩
  have h4 := mul_le_mul_of_nonneg_right (pow_le_one₀ hg.le hg1.le (n := 4)) hP.le
  linarith

theorem reverse_bound (hg : 0 < g) (hg1 : g < 1) (hq : 72 / g ^ 4 ≤ Q) (hp : Q ≤ P) :
    tR g P Q ≤ -L g / 2 := by
  obtain ⟨hQ, h2, _, _⟩ := threshold hg hg1 hq hp
  have h := V_half hg hg1 (mul_pos hg hQ).le (by linarith only [h2])
  unfold tR
  linarith only [log_ratio hg hg1 hQ.le hp, h]

theorem t_le (hg : 0 < g) (hg1 : g < 1) (hx : 0 ≤ x) (hxp : x ≤ P) (Q : ℝ) :
    t g P Q x ≤ t₀ g P Q := by
  have hP := hx.trans hxp
  unfold t t₀ V
  apply add_le_add_right
  apply log_le_log (by positivity)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_nonneg (sub_nonneg.mpr hg1.le) (sub_nonneg.mpr hxp)]

theorem t₀_log (hg : 0 < g) (hP : 0 < P) (hQ : 0 < Q) :
    t₀ g P Q ≤ log (1 + Q / P / g) := by
  have he : t₀ g P Q = log (1 + Q / (1 + g * P)) - log (1 + g * Q / (1 + P)) := by
    unfold t₀ V B₁ B₂
    rw [← log_mul (by positivity) (by positivity), ← log_div (by positivity) (by positivity)]
    congr 1
    field_simp
  rw [he]
  refine (sub_le_self _ (log_nonneg (le_add_of_nonneg_right (by positivity)))).trans ?_
  apply log_le_log (by positivity)
  apply add_le_add_right
  field_simp
  linarith

theorem z_eq (hg : 0 < g) (hP : 0 < P) (hQ : 0 < Q) (hx : 0 ≤ x) :
    z g P Q x = log (1 + (P - x) * (g ^ 2 * Q - 1 + g) / ((1 + g * x) * B₁ g P Q)) := by
  unfold z B₁
  rw [← log_mul (by positivity) (by positivity)]
  congr 1
  field_simp
  ring

theorem z_pos (hg : 0 < g) (hg1 : g < 1) (hq : 72 / g ^ 4 ≤ Q) (hp : Q ≤ P)
    (hx : 0 ≤ x) (hxp : x < P) : 0 < z g P Q x := by
  obtain ⟨hQ, h2, _, _⟩ := threshold hg hg1 hq hp
  have hP := hQ.trans_le hp
  rw [z_eq hg hP hQ hx]
  have hk : 0 < g ^ 2 * Q - 1 + g := by linarith
  have hd : 0 < B₁ g P Q := by unfold B₁; positivity
  exact log_pos (lt_add_of_pos_right _ (div_pos (mul_pos (sub_pos.mpr hxp) hk) (by positivity)))

theorem z_lower (hg : 0 < g) (hg1 : g < 1) (hq : 72 / g ^ 4 ≤ Q) (hp : Q ≤ P) :
    log (1 + g * (Q / P) / (24 * ε g)) ≤ z g P Q (ε g * P) := by
  obtain ⟨hQ, h2, he, h1⟩ := threshold hg hg1 hq hp
  have hP := hQ.trans_le hp
  obtain ⟨he₀, he₁⟩ := ε_bounds hg hg1
  have hb : 0 < B₁ g P Q := by unfold B₁; positivity
  have hn : P * g ^ 2 * Q / 4 ≤ (P - ε g * P) * (g ^ 2 * Q - 1 + g) := by
    have h := mul_le_mul (show P / 2 ≤ P - ε g * P by
      linarith [mul_le_mul_of_nonneg_right he₁ hP.le])
      (show g ^ 2 * Q / 2 ≤ g ^ 2 * Q - 1 + g by linarith)
      (by positivity) (by linarith [mul_le_mul_of_nonneg_right he₁ hP.le])
    linarith only [h]
  have hd : (1 + g * (ε g * P)) * B₁ g P Q ≤ 6 * g * ε g * P ^ 2 := by
    have hB : B₁ g P Q ≤ 3 * P := by
      unfold B₁
      linarith [mul_le_of_le_one_left hQ.le hg1.le]
    have h := mul_le_mul (show 1 + g * (ε g * P) ≤ 2 * g * (ε g * P) by linarith)
      hB hb.le (by positivity)
    linarith only [h]
  rw [z_eq hg hP hQ (by positivity)]
  apply log_le_log (by positivity)
  apply add_le_add_right
  calc
    _ = (P * g ^ 2 * Q / 4) / (6 * g * ε g * P ^ 2) := by field_simp; ring
    _ ≤ _ := div_le_div₀ (le_trans (by positivity) hn) hn (by positivity) hd

theorem z_endpoint (hg : 0 < g) (hg1 : g < 1) (hq : 72 / g ^ 4 ≤ Q) (hp : Q ≤ P) :
    2 * t₀ g P Q ≤ z g P Q (ε g * P) := by
  have hQ := (threshold hg hg1 hq hp).1
  have hP := hQ.trans_le hp
  have hδ : Q / P ≤ 1 := (div_le_one hP).mpr hp
  have hδ' := div_pos hQ hP
  have h : (1 + Q / P / g) ^ 2 ≤ 1 + g * (Q / P) / (24 * ε g) := by
    generalize Q / P = d at *
    unfold ε
    field_simp
    linarith only [mul_le_mul_of_nonneg_right (show 2 * g + d ≤ 3 by linarith) hδ'.le]
  have hl := log_le_log (by positivity) h
  rw [log_pow] at hl
  norm_num at hl
  exact le_trans (by linarith only [t₀_log hg hP hQ, hl]) (z_lower hg hg1 hq hp)

theorem continuous_cross (hg : 0 < g) (hg1 : g < 1) (hQ : 0 < Q) (hP : 0 < P) :
    ContinuousOn (cross g P Q) (Set.Icc (ε g * P) P) := by
  have he := (ε_bounds hg hg1).1
  have hx : ∀ x ∈ Set.Icc (ε g * P) P, 0 < x := fun _ h => (mul_pos he hP).trans_le h.1
  have hd : ∀ x ∈ Set.Icc (ε g * P) P, 1 + g * x ≠ 0 :=
    fun x h => (add_pos one_pos (mul_pos hg (hx x h))).ne'
  have hc : ContinuousOn (fun x : ℝ => 1 + g * x) (Set.Icc (ε g * P) P) :=
    continuousOn_const.add (continuousOn_const.mul continuousOn_id)
  have hc' : ContinuousOn (fun x : ℝ => 1 + x) (Set.Icc (ε g * P) P) :=
    continuousOn_const.add continuousOn_id
  have hz : ContinuousOn (z g P Q) (Set.Icc (ε g * P) P) := by
    refine (((hc'.add continuousOn_const).div hc hd).log ?_).add continuousOn_const
    intro x h
    have := hx x h
    change (1 + x + g * Q) / (1 + g * x) ≠ 0
    positivity
  have ht : ContinuousOn (t g P Q) (Set.Icc (ε g * P) P) := by
    refine continuousOn_const.add ((hc'.div hc hd).log ?_)
    intro x h
    have := hx x h
    change (1 + x) / (1 + g * x) ≠ 0
    positivity
  exact (continuousOn_const.mul hz).add (continuousOn_const.mul ht)

theorem endpoints (hg : 0 < g) (hg1 : g < 1) (hq : 72 / g ^ 4 ≤ Q) (hp : Q ≤ P) :
    0 ≤ cross g P Q (ε g * P) ∧ cross g P Q P < 0 := by
  have hQ := (threshold hg hg1 hq hp).1
  have hP := hQ.trans_le hp
  have hL := L_pos hg hg1
  obtain ⟨hl, hr⟩ := zR_bounds hg hg1 hQ.le hP
  obtain ⟨he, he'⟩ := ε_bounds hg hg1
  have ht := (t₀_bounds hg hg1 hP.le hQ).1
  have ht' := t_le hg hg1 (mul_pos he hP).le
    (mul_le_of_le_one_left hP.le (show ε g ≤ 1 by linarith)) Q
  constructor
  · have hs : L g / 2 ≤ -tR g P Q := by linarith only [reverse_bound hg hg1 hq hp]
    have hm := mul_le_mul hs (z_endpoint hg hg1 hq hp) (by positivity) (by linarith)
    unfold cross
    linarith only [hm, mul_le_mul_of_nonpos_left ht' hr.le, mul_le_mul_of_nonneg_right hl ht.le]
  · have heq : z g P Q P = 0 := by rw [z_eq hg hP hQ hP.le]; simp
    unfold cross
    rw [heq, mul_zero, zero_add]
    exact mul_neg_of_neg_of_pos hr ht

/-- The right endpoint is excluded by strict negativity at P.
At any root the active phase has strictly positive t and z. -/
theorem root (hg : 0 < g) (hg1 : g < 1) (hq : 72 / g ^ 4 ≤ Q) (hp : Q ≤ P) :
    ∃ x ∈ Set.Ico (ε g * P) P, cross g P Q x = 0 ∧ 0 < t g P Q x ∧ 0 < z g P Q x := by
  have hQ := (threshold hg hg1 hq hp).1
  have hP := hQ.trans_le hp
  obtain ⟨he, he'⟩ := ε_bounds hg hg1
  have hle := mul_le_of_le_one_left hP.le (show ε g ≤ 1 by linarith)
  obtain ⟨ha, hb⟩ := endpoints hg hg1 hq hp
  obtain ⟨x, hx, hx0⟩ := intermediate_value_Icc' hle (continuous_cross hg hg1 hQ hP)
    (show (0 : ℝ) ∈ Set.Icc (cross g P Q P) (cross g P Q (ε g * P)) from ⟨hb.le, ha⟩)
  have hxp : x < P := hx.2.lt_of_ne (by intro h; subst x; exact hb.ne hx0)
  have hz := z_pos hg hg1 hq hp ((mul_pos he hP).le.trans hx.1) hxp
  refine ⟨x, ⟨hx.1, hxp⟩, hx0, ?_, hz⟩
  have hr : 0 < -tR g P Q := by linarith only [reverse_bound hg hg1 hq hp, L_pos hg hg1]
  have hzr := (zR_bounds hg hg1 hQ.le hP).2
  by_contra! h
  unfold cross at hx0
  exact (add_pos_of_pos_of_nonneg (mul_pos hr hz) (mul_nonneg_of_nonpos_of_nonpos hzr.le h)).ne' hx0

def mass (g P Q x : ℝ) := t g P Q x / (t g P Q x - tR g P Q)

theorem balance (hg : 0 < g) (hg1 : g < 1) (hq : 72 / g ^ 4 ≤ Q) (hp : Q ≤ P) :
    ∃ x ∈ Set.Ico (ε g * P) P, 0 < mass g P Q x ∧ mass g P Q x < 1 ∧
      mass g P Q x * tR g P Q + (1 - mass g P Q x) * t g P Q x = 0 ∧
      mass g P Q x * zR g P Q + (1 - mass g P Q x) * z g P Q x = 0 := by
  obtain ⟨x, hx, hx0, ht, _⟩ := root hg hg1 hq hp
  have hr : tR g P Q < 0 := by linarith only [reverse_bound hg hg1 hq hp, L_pos hg hg1]
  have hd := sub_pos.mpr (hr.trans ht)
  refine ⟨x, hx, div_pos ht hd, (div_lt_one hd).mpr (by linarith), ?_, ?_⟩
  · unfold mass
    field_simp
    ring
  · unfold mass
    unfold cross at hx0
    field_simp
    linarith only [hx0]

theorem mass_bound {w : ℝ} (hg : 0 < g) (hg1 : g < 1) (hq : 72 / g ^ 4 ≤ Q)
    (hp : Q ≤ P) (hx : x ∈ Set.Ico (ε g * P) P) (hw : 0 < w) (hw1 : w < 1)
    (ht : w * tR g P Q + (1 - w) * t g P Q x = 0) :
    (1 + P) * w ≤ 2 / (g * L g) * Q := by
  have hQ := (threshold hg hg1 hq hp).1
  have hP := hQ.trans_le hp
  have hL := L_pos hg hg1
  have hx0 := (mul_pos (ε_bounds hg hg1).1 hP).le.trans hx.1
  obtain ⟨ht₀, ht'⟩ := t₀_bounds hg hg1 hP.le hQ
  have hh : w * (L g / 2) ≤ t₀ g P Q := by
    linarith only [ht, mul_le_mul_of_nonneg_left (reverse_bound hg hg1 hq hp) hw.le,
      mul_le_mul_of_nonneg_left (t_le hg hg1 hx0 hx.2.le Q) (sub_pos.mpr hw1).le,
      mul_pos hw ht₀]
  have h := (le_div_iff₀ (by positivity)).mp (hh.trans ht')
  have h' := mul_le_mul_of_nonneg_left (show g * (1 + P) ≤ 1 + g * P by linarith)
    (show 0 ≤ w * (L g / 2) by positivity)
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  linarith only [h, h']

def coeff (g : ℝ) := 2 / (g * L g) * (A g / g) + A g / ε g

/-- Finite-power scalar bound for the weighted loss in 4U − B. -/
theorem balanced_loss (hg : 0 < g) (hg1 : g < 1) (hq : 72 / g ^ 4 ≤ Q) (hp : Q ≤ P) :
    ∃ x ∈ Set.Ico (ε g * P) P, ∃ w ∈ Set.Ioo (0 : ℝ) 1,
      w * tR g P Q + (1 - w) * t g P Q x = 0 ∧
      w * zR g P Q + (1 - w) * z g P Q x = 0 ∧
      w * (L g - V g (g * Q)) + (1 - w) * (L g - V g x) ≤ coeff g / (1 + P) := by
  obtain ⟨x, hx, hw, hw1, ht, hz⟩ := balance hg hg1 hq hp
  let w := mass g P Q x
  refine ⟨x, hx, w, ⟨hw, hw1⟩, ht, hz, ?_⟩
  have hQ := (threshold hg hg1 hq hp).1
  have hP := hQ.trans_le hp
  have hL := L_pos hg hg1
  obtain ⟨he, he'⟩ := ε_bounds hg hg1
  have hx0 := (mul_pos he hP).le.trans hx.1
  obtain ⟨hr, hr'⟩ := V_loss hg hg1 (mul_pos hg hQ).le
  obtain ⟨ha, ha'⟩ := V_loss hg hg1 hx0
  have hR : Q * (L g - V g (g * Q)) ≤ A g / g := by
    rw [le_div_iff₀ hg]
    linarith only [hr, (le_div_iff₀ (by positivity)).mp hr']
  have hA : (1 + P) * (L g - V g x) ≤ A g / ε g := by
    rw [le_div_iff₀ he]
    have h : ε g * (1 + P) ≤ 1 + x := by linarith only [he', hx.1]
    linarith only [mul_le_mul_of_nonneg_right h ha, (le_div_iff₀ (by positivity)).mp ha']
  have hm := mass_bound hg hg1 hq hp hx hw hw1 ht
  rw [le_div_iff₀ (by positivity)]
  unfold coeff
  dsimp only [w]
  linarith only [mul_le_mul_of_nonneg_right hm hr, hA,
    mul_le_mul_of_nonneg_left hR (show 0 ≤ 2 / (g * L g) by positivity),
    mul_nonneg (mul_pos hw (add_pos one_pos hP)).le ha]

end Two

def U (g P Q : ℝ) := (log (B₁ g P Q) + log (B₂ g P Q) + L g) / 4

/-- The complementary one-sender estimate, valid even at Q = 0. -/
theorem one_sender (hg : 0 < g) (hP : 0 ≤ P) (hQ : 0 ≤ Q) :
    4 * (U g P Q - log (1 + P) / 2) ≤ (g * Q + (1 - g + Q) / g) / (1 + P) := by
  have h₁ := log_le_sub_one_of_pos
    (show 0 < B₁ g P Q / (1 + P) by unfold B₁; positivity)
  have h₂ := log_le_sub_one_of_pos
    (show 0 < B₂ g P Q / (g * (1 + P)) by unfold B₂; positivity)
  have hb₁ : 0 < B₁ g P Q := by unfold B₁; positivity
  have hb₂ : 0 < B₂ g P Q := by unfold B₂; positivity
  rw [log_div hb₁.ne' (by positivity)] at h₁
  rw [log_div hb₂.ne' (by positivity), log_mul hg.ne' (by positivity)] at h₂
  have h : B₁ g P Q / (1 + P) - 1 + (B₂ g P Q / (g * (1 + P)) - 1) =
      (g * Q + (1 - g + Q) / g) / (1 + P) := by
    unfold B₁ B₂
    field_simp
    ring
  unfold U L
  linarith only [h₁, h₂, h]

end Letters.Sharp
