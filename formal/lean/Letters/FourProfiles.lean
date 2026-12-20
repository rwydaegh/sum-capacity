import Letters.Profiles
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Topology.Algebra.Monoid

/-!
# Four-component profiles in doubled units

The four signal coordinates correspond to `M₁, V₁, M₂, V₂`. The four entropy
functions correspond to conditioning on neither sender, either one, or both.
All four functions and powers must be approximated by the same admissible tuple.
-/

noncomputable section

namespace Letters.FourProfiles

abbrev Coeff := Fin 4 → ℝ

def energy (u : Coeff) : ℝ := ∑ i, u i ^ 2

theorem energy_nonneg (u : Coeff) : 0 ≤ energy u :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem continuous_energy : Continuous energy :=
  continuous_finsetSum _ fun i _ => (continuous_apply i).pow 2

/-- The closed upper hemisphere in five real coordinates. -/
def hemisphere : Set (Coeff × ℝ) :=
  {p | energy p.1 + p.2 ^ 2 = 1 ∧ 0 ≤ p.2}

theorem hemisphere_compact : IsCompact hemisphere := by
  refine (isCompact_Icc (a := ((fun _ : Fin 4 => (-1 : ℝ)), (0 : ℝ)))
    (b := ((fun _ : Fin 4 => (1 : ℝ)), (1 : ℝ)))).of_isClosed_subset ?_ ?_
  · have hs : Continuous (fun p : Coeff × ℝ => energy p.1 + p.2 ^ 2) :=
      (continuous_energy.comp continuous_fst).add (continuous_snd.pow 2)
    exact (isClosed_eq hs (continuous_const (y := 1))).inter
      (isClosed_le (continuous_const (y := 0)) continuous_snd)
  · rintro ⟨u, w⟩ ⟨he, hw⟩
    change energy u + w ^ 2 = 1 at he
    have hu (i : Fin 4) : -1 ≤ u i ∧ u i ≤ 1 := by
      have hi : u i ^ 2 ≤ energy u :=
        Finset.single_le_sum (f := fun j => u j ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
      constructor <;> nlinarith [sq_nonneg w, sq_nonneg (u i + 1), sq_nonneg (u i - 1)]
    exact ⟨⟨fun i => (hu i).1, hw⟩, fun i => (hu i).2,
      show w ≤ 1 by nlinarith [energy_nonneg u, sq_nonneg (w - 1)]⟩

abbrev Direction := ↥hemisphere

theorem scale_pos (z : Coeff) : 0 < 1 + energy z :=
  add_pos_of_pos_of_nonneg zero_lt_one (energy_nonneg z)

private theorem energy_div (z : Coeff) (r : ℝ) :
    energy (fun i => z i / r) = energy z / r ^ 2 := by
  simp only [energy, div_pow, Finset.sum_div]

/-- Joint normalization is defined for all physical coefficients, including zeros. -/
def normalize (z : Coeff) : Direction :=
  let r := Real.sqrt (1 + energy z)
  ⟨((fun i => z i / r), 1 / r), by
    change energy (fun i => z i / r) + (1 / r) ^ 2 = 1 ∧ 0 ≤ 1 / r
    constructor
    · rw [energy_div, div_pow, one_pow, ← add_div, add_comm (energy z),
        Real.sq_sqrt (scale_pos z).le, div_self (scale_pos z).ne']
    · exact div_nonneg zero_le_one (Real.sqrt_nonneg _)⟩

theorem recover (z : Coeff) (i : Fin 4) :
    (normalize z).val.1 i / (normalize z).val.2 = z i := by
  let r := Real.sqrt (1 + energy z)
  change z i / r / (1 / r) = z i
  rw [div_div_div_cancel_right₀ (Real.sqrt_pos.mpr (scale_pos z)).ne', div_one]

def variance (t : ℝ) (p : Direction) : ℝ :=
  p.val.2 ^ 2 + t * energy p.val.1

theorem variance_bounds {t : ℝ} (ht : t ≤ 1) (p : Direction) :
    t ≤ variance t p ∧ variance t p ≤ 1 := by
  have he : energy p.val.1 + p.val.2 ^ 2 = 1 := p.property.1
  unfold variance
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.mpr ht) (sq_nonneg p.val.2)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr ht) (energy_nonneg p.val.1)]

/-- Scaling back restores thermal variance one and the four independent jitters. -/
theorem variance_normalize (t : ℝ) (z : Coeff) :
    (1 + energy z) * variance t (normalize z) = 1 + t * energy z := by
  let r := Real.sqrt (1 + energy z)
  change (1 + energy z) * ((1 / r) ^ 2 + t * energy (fun i => z i / r)) = _
  rw [energy_div, div_pow, one_pow, Real.sq_sqrt (scale_pos z).le, ← mul_div_assoc,
    ← add_div, mul_div_cancel₀ _ (scale_pos z).ne']

/-- The rms displacement bound from four component powers at most `1 + 1/t`. -/
def displacement (t : ℝ) (p q : Direction) : ℝ :=
  2 * Real.sqrt (1 + 1 / t) * Real.sqrt (energy (p.val.1 - q.val.1))

/-- Doubled entropy change from displacement at fixed variance, followed by
a variance change at fixed signal. -/
def oscillation (t : ℝ) (p q : Direction) : ℝ :=
  2 * displacement t p q / Real.sqrt (variance t p) +
    displacement t p q ^ 2 / variance t p +
    |Real.log (variance t p) - Real.log (variance t q)|

abbrev Profile := Fin 4 → Direction → ℝ

variable {A : Type*}

theorem equicontinuous_of_oscillation (f : A → Profile) {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1)
    (h : ∀ a i p q, |f a i p - f a i q| ≤ oscillation t p q) :
    Equicontinuous (fun z : A × Fin 4 => f z.1 z.2) := by
  have hvar : Continuous (variance t) := by
    have hu : Continuous (fun p : Direction => p.val.1) := by fun_prop
    exact (show Continuous (fun p : Direction => p.val.2 ^ 2) by fun_prop).add
      (continuous_const.mul (continuous_energy.comp hu))
  have hlog := hvar.log (fun p => (ht.trans_le (variance_bounds ht' p).1).ne')
  intro p
  apply Metric.equicontinuousAt_of_continuity_modulus (oscillation t p)
  · have hd : Continuous (displacement t p) := by
      have hu : Continuous (fun q : Direction => p.val.1 - q.val.1) := by fun_prop
      exact continuous_const.mul (continuous_energy.comp hu).sqrt
    have hc : Continuous (oscillation t p) :=
      (((continuous_const (y := (2 : ℝ))).mul hd).div_const (Real.sqrt (variance t p)) |>.add
        ((hd.pow 2).div_const (variance t p))).add
        ((continuous_const (y := Real.log (variance t p))).sub hlog).abs
    have hz : oscillation t p p = 0 := by simp [oscillation, displacement, energy]
    simpa only [hz] using hc.continuousAt (x := p) |>.tendsto
  · exact Filter.Eventually.of_forall fun q z => by
      simpa only [Real.dist_eq] using h z.1 z.2 p q


/-- Restore the doubled logarithmic scale. -/
def physical (f : Profile) (i : Fin 4) (z : Coeff) : ℝ :=
  Real.log (1 + energy z) + f i (normalize z)

/-- The first profile and coefficient vector give the positive entropy in a row.
The second pair gives its subtracted entropy. -/
def row (f : Profile) (i j : Fin 4) (z z' : Coeff) : ℝ :=
  physical f i z - physical f j z'

structure Matches (f : A → Profile) (power : A → Coeff) (ε : ℝ) (a b : A) : Prop where
  profile : ∀ i p, |f a i p - f b i p| < ε
  powers : ∀ j, |power a j - power b j| < ε

variable {f : A → Profile} {power : A → Coeff} {ε : ℝ} {a b : A}

/-- The logarithmic term cancels even for unbounded physical coefficients. -/
theorem Matches.physical_error (h : Matches f power ε a b) (i : Fin 4) (z : Coeff) :
    |physical (f a) i z - physical (f b) i z| < ε := by
  simpa only [physical, add_sub_add_left_eq_sub] using h.profile i (normalize z)

theorem Matches.row_error (h : Matches f power ε a b) (i j : Fin 4) (z z' : Coeff) :
    |row (f a) i j z z' - row (f b) i j z z'| < 2 * ε := by
  obtain ⟨hl, hu⟩ := abs_lt.mp (h.physical_error i z)
  obtain ⟨hl', hu'⟩ := abs_lt.mp (h.physical_error j z')
  unfold row
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-- Select actual tuples at bounded length. This version does not require the
family to be closed under repetitions. The retained maximum is positive when
the family is nonempty and every length is positive. -/
theorem finite_list [Nonempty A] (f : A → Profile) (power : A → Coeff) (n : A → ℕ)
    (hn : ∀ a, 0 < n a) {B t : ℝ} (ht : 0 < t) (ht' : t ≤ 1)
    (hf : ∀ a i p, |f a i p| ≤ B) (hp : ∀ a j, |power a j| ≤ B)
    (hosc : ∀ a i p q, |f a i p - f a i q| ≤ oscillation t p q) (hε : 0 < ε) :
    ∃ (d : ℕ) (s : Finset A), 0 < d ∧ (∀ b ∈ s, n b ≤ d) ∧
      ∀ a, ∃ b ∈ s, Matches f power ε a b := by
  let : CompactSpace Direction := isCompact_iff_compactSpace.mp hemisphere_compact
  obtain ⟨s, hs⟩ := Profiles.finite_representatives f power hf hp
    (equicontinuous_of_oscillation f ht ht' hosc) hε
  obtain ⟨a₀⟩ := ‹Nonempty A›
  obtain ⟨b₀, hb₀, _⟩ := hs a₀
  refine ⟨s.sup n, s, (hn b₀).trans_le (Finset.le_sup hb₀),
    fun _ hb => Finset.le_sup hb, fun a => ?_⟩
  obtain ⟨b, hb, h1, h2⟩ := hs a
  exact ⟨b, hb, h1, h2⟩

/-- If independent repetitions preserve profiles and powers, every tuple in
the list can have the same length. -/
theorem finite_one_length (f : A → Profile) (power : A → Coeff) (n : A → ℕ)
    (hn : ∀ a, 0 < n a)
    (hrep : ∀ a k, 0 < k → ∃ b, n b = n a * k ∧ f b = f a ∧ power b = power a)
    {B t : ℝ} (ht : 0 < t) (ht' : t ≤ 1)
    (hf : ∀ a i p, |f a i p| ≤ B) (hp : ∀ a j, |power a j| ≤ B)
    (hosc : ∀ a i p q, |f a i p - f a i q| ≤ oscillation t p q) (hε : 0 < ε) :
    ∃ (d : ℕ) (s : Finset A), 0 < d ∧ (∀ b ∈ s, n b = d) ∧
      ∀ a, ∃ b ∈ s, Matches f power ε a b := by
  let : CompactSpace Direction := isCompact_iff_compactSpace.mp hemisphere_compact
  obtain ⟨d, s, hd, hn', hs⟩ := Profiles.finite_one_length f power n hn hrep hf hp
    (equicontinuous_of_oscillation f ht ht' hosc) hε
  refine ⟨d, s, hd, hn', fun a => ?_⟩
  obtain ⟨b, hb, h1, h2⟩ := hs a
  exact ⟨b, hb, h1, h2⟩

/-- For either sender the matched powers, with jitter on both components,
satisfy the provisional power bound used before the common rescaling. -/
theorem Matches.power_bound {t τ : ℝ} (h : Matches f power t a b) (i j : Fin 4)
    (ht : 0 ≤ t) (hτ : τ ^ 2 ≤ 1) (ha : power a i + τ ^ 2 * power a j ≤ 1) :
    power b i + t + τ ^ 2 * (power b j + t) ≤ 1 + 4 * t := by
  have hi := (abs_lt.mp (h.powers i)).1
  have hj := (abs_lt.mp (h.powers j)).1
  have hv := mul_le_mul_of_nonneg_left hj.le (sq_nonneg τ)
  have hc := mul_le_mul_of_nonneg_right hτ ht
  linarith

end Letters.FourProfiles
