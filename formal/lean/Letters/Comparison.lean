import Letters.Price
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Filter.AtTopBot.Archimedean

/-! The two one-sided estimates imply the quantitative gap. We state them
using arbitrary positive tolerances. This avoids assigning a real liminf to
a possibly unbounded sequence. All powers below are real. -/
namespace Letters.Comparison

open Filter Price

noncomputable def gain (g : ℝ) : ℝ := (1 - g)^2 * (1 + g) / (8 * g^3)

theorem gain_eq {g : ℝ} (hg : 0 < g) (hg1 : g < 1) :
    gain g = α g * m₀ g * L g := by
  have hL := L_pos hg hg1
  unfold gain α m₀ A
  field_simp
  ring

theorem gain_pos {g : ℝ} (hg : 0 < g) (hg1 : g < 1) : 0 < gain g := by
  rw [gain_eq hg hg1]
  exact mul_pos (mul_pos (α_pos hg hg1) (m₀_pos hg hg1)) (L_pos hg hg1)

theorem half : gain (1 / 2) = 3 / 8 := by norm_num [gain]

/-- An explicit sufficient threshold for the last subtraction only. -/
theorem subtract {B C k : ℝ} (hB : 0 < B) (hk : 1 < k)
    (hlarge : C ≤ B * k) :
    B / k ≤ C / (1 + (k^3)⁻¹) - (C - B / (k - 1)) := by
  have hk0 : 0 < k := by linarith
  have hk1 : 0 < k - 1 := by linarith
  have he : C / (1 + (k^3)⁻¹) = C - C / (k^3 + 1) := by
    field_simp
    ring
  have haux : C / (k^3 + 1) ≤ B / (k * (k - 1)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc
      _ ≤ B * k * (k * (k - 1)) := mul_le_mul_of_nonneg_right hlarge (by positivity)
      _ ≤ B * (k^3 + 1) := by nlinarith [mul_pos hB (sq_pos_of_pos hk0)]
  have hid : B / (k * (k - 1)) = B / (k - 1) - B / k := by field_simp; ring
  rw [he]
  linarith

def upper (f : ℕ → ℝ) (u : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, f n ≤ u + ε

def lower (f : ℕ → ℝ) (u : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, u - ε ≤ f n

theorem compare {p U long short : ℕ → ℝ} {a b c : ℝ}
    (hs : lower (fun n => p n * (U n - short n)) a)
    (hl : upper (fun n => p n * (U n - long n)) b)
    (hc : c ≤ a - b) :
    lower (fun n => p n * (long n - short n)) c := by
  intro ε hε
  filter_upwards [hs (ε/2) (by positivity), hl (ε/2) (by positivity)] with n h₁ h₂
  linarith

theorem strict {p long short : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (hp : ∀ᶠ n in atTop, 0 < p n)
    (h : lower (fun n => p n * (long n - short n)) c) :
    ∀ᶠ n in atTop, short n < long n := by
  filter_upwards [hp, h (c/2) (by positivity)] with n hn he
  exact sub_pos.mp (pos_of_mul_pos_right (show 0 < p n * (long n - short n) by
    linarith) hn.le)

abbrev Region := ℕ → ℝ → ℝ → ℝ
def P (K N : ℕ) : ℝ := (N : ℝ) ^ K
def Q (K N : ℕ) : ℝ := (N : ℝ) ^ (K - 1)
noncomputable def ref (g p q : ℝ) : ℝ :=
  (Real.log (1 + p + g*q) + Real.log (1 + g*p + q) + L g) / 4

noncomputable def loss (H : Region) (g : ℝ) (K d N : ℕ) :=
  P K N * (ref g (P K N) (Q K N) - H d (P K N) (Q K N))

/-- The inputs correspond to the long and short letter bounds. A single function H
is used on both sides. No mutual information hypothesis is hidden in H. -/
def LongEstimate (H : Region) (g : ℝ) : Prop :=
  ∀ᶠ K : ℕ in atTop, upper (fun N => loss H g K N N)
    (C g - α g * m₀ g * L g / ((K : ℝ) - 1))

def ShortEstimate (H : Region) (g : ℝ) : Prop :=
  ∀ᶠ K : ℕ in atTop, ∀ d : ℕ, 0 < d → 128*d ≤ K →
    lower (loss H g K d) (C g / (1 + ((K : ℝ)^3)⁻¹))

theorem quantitative {H : Region} {g : ℝ} (hg : 0 < g) (hg1 : g < 1)
    (hl : LongEstimate H g) (hs : ShortEstimate H g) :
    ∀ᶠ K : ℕ in atTop, ∀ d : ℕ, 0 < d → 128*d ≤ K →
      lower (fun N => P K N * (H N (P K N) (Q K N) - H d (P K N) (Q K N)))
        (gain g / K) := by
  have hb := gain_pos hg hg1
  have hlim : Tendsto (fun k : ℕ => (k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [hl, hs, hlim.eventually (eventually_gt_atTop 1),
    hlim.eventually (eventually_ge_atTop (C g / gain g))] with k h₁ h₂ hk hc
  intro d hd hd'
  rw [← gain_eq hg hg1] at h₁
  refine compare (p := P k) (U := fun n => ref g (P k n) (Q k n))
    (short := fun n => H d (P k n) (Q k n))
    (long := fun n => H n (P k n) (Q k n)) (h₂ d hd hd') h₁ ?_
  apply subtract hb hk
  rw [mul_comm]
  exact (div_le_iff₀ hb).mp hc

/-- K may depend on d. The resulting powers must stay inside the quantifier. -/
theorem no_fixed_limit {H : Region} {g : ℝ} (hg : 0 < g) (hg1 : g < 1)
    (hl : LongEstimate H g) (hs : ShortEstimate H g) (d : ℕ) (hd : 0 < d) :
    ∃ K : ℕ, 128*d ≤ K ∧ ∀ᶠ N in atTop, d < N ∧
      H d (P K N) (Q K N) < H N (P K N) (Q K N) := by
  obtain ⟨K,hK,hlow⟩ := ((eventually_ge_atTop (128*d)).and (quantitative hg hg1 hl hs)).exists
  have hk : 0 < K := lt_of_lt_of_le (by positivity) hK
  have hp : ∀ᶠ N : ℕ in atTop, 0 < P K N := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    unfold P
    positivity
  exact ⟨K,hK,(eventually_gt_atTop d).and (strict (div_pos (gain_pos hg hg1)
    (by positivity)) hp (hlow d hd hK))⟩

end Letters.Comparison
