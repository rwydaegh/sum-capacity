import Letters.SenderRanks
import Letters.HeatTests

/-! Smoothing the two finite senders on the same complementary subspaces
as the private-rate comparison. The two receiver orders have different
signed gains, but their projected score energies agree after reflection. -/

noncomputable section

namespace Letters.Sender

open Real MeasureTheory InformationTheory Channel Finset
open scoped ENNReal

variable {n : ℕ} (u v : Sender n) {a b g t : ℝ}

/-- The two actual center experiments have a single information budget.
Here the traces and the total divergence have not been divided by n. -/
theorem center_budget (ha : a ^ 2 = g) (hb : b ^ 2 = g) (hg : 1 / 4 ≤ g)
    (hg' : g < 1) (hn : 0 < (n : ℝ)) :
    let M := SharedNoise.centerLaw u v a g
    let N := SharedNoise.centerLaw v u b g
    2 * (klDiv M (M.fst.prod M.snd)).toReal + 2 * (klDiv N (N.fst.prod N.snd)).toReal ≤
      (n : ℝ) * u.gap v a b g := by
  dsimp only
  rw [(SharedNoise.center_shared u v a hg hg'.le).2,
    (SharedNoise.center_shared v u b hg hg'.le).2]
  have h := u.shared_bound v ha hb hg hg'.le hn
  unfold sharedMean at h
  field_simp at h
  linarith only [h]

private theorem combine_warm {s x y R I J C Δ : ℝ}
    (ht : 2 ≤ t) (hs : 0 < s) (hs' : s ≤ 1) (hg : s ^ 2 = g)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hR : x + y ≤ R) (hC : R ≤ C * Δ) (hI : I + J ≤ Δ)
    (h₁ : (1 - s) * (y + s * (1 - 1 / t) * x) ≤ I + 4 * Heated.error s t R)
    (h₂ : (1 - s) * (x + s * (1 - 1 / t) * y) ≤ J + 4 * Heated.error s t R) :
    (1 - g) * (x + y) ≤ (1 + ((1 + 8 * √(2 / s)) * C) / √t) * Δ := by
  have ht' : 0 < t := by linarith
  have hh : (1 - s) * s * (x + y) / t ≤ R / √t := by
    have hc : (1 - s) * s ≤ 1 := (mul_le_of_le_one_left hs.le (by linarith)).trans hs'
    apply le_trans (b := R / t)
    · exact div_le_div_of_nonneg_right
        ((mul_le_of_le_one_left (add_nonneg hx hy) hc).trans hR) ht'.le
    · exact div_le_div_of_nonneg_left ((add_nonneg hx hy).trans hR) (by positivity)
        (sqrt_le_self_iff.mpr (Or.inr (by linarith)))
  calc
    _ ≤ Δ + 8 * Heated.error s t R + (1 - s) * s * (x + y) / t := by
      rw [← hg]
      simp only [div_eq_mul_inv] at h₁ h₂ ⊢
      linarith only [h₁, h₂, hI]
    _ ≤ Δ + 8 * Heated.error s t R + R / √t := by gcongr
    _ = Δ + ((1 + 8 * √(2 / s)) / √t) * R := by unfold Heated.error; ring
    _ ≤ Δ + ((1 + 8 * √(2 / s)) / √t) * (C * Δ) :=
      add_le_add_right (mul_le_mul_of_nonneg_left hC (by positivity)) _
    _ = _ := by ring

/-- The factor for the term that decays as the inverse standard deviation. -/
def warmFactor (g : ℝ) := (1 + 8 * √(2 / √g)) * rankFactor g

theorem warmFactor_nonneg (hg : 0 < g) (hg' : g < 1) : 0 ≤ warmFactor g := by
  have hc := rankFactor_pos hg hg'
  unfold warmFactor
  positivity

/-- Sum of active Fisher traces per coordinate, with the same basis
and axis choices for every noise level. -/
def activePair (a g t : ℝ) :=
  let e := u.rankBasis g
  let s := u.rankAxes v a g
  ((u.mul (√g)).activeTrace e s t + (v.mul (√g)).activeTrace e sᶜ t) / n

theorem activePair_nonneg (a g t : ℝ) : 0 ≤ u.activePair v a g t :=
  div_nonneg (add_nonneg (activeTrace_nonneg _ _ _ _) (activeTrace_nonneg _ _ _ _))
    (Nat.cast_nonneg _)

theorem activePair_le_risk (ha : a ^ 2 = g) (hn : 0 < (n : ℝ)) (ht : 1 ≤ t) :
    u.activePair v a g t ≤ u.rankRisk v a g := by
  let e := u.rankBasis g
  let s := u.rankAxes v a g
  let U := u.mul (√g)
  let V := v.mul (√g)
  have he := u.rank_risk_eq v ha hn
  apply (div_le_iff₀ hn).mpr
  rw [mul_comm, ← he]
  exact (add_le_add (U.activeTrace_le e s ht) (V.activeTrace_le e sᶜ ht)).trans
    (le_add_of_nonneg_right (add_nonneg (U.errorTrace_nonneg e sᶜ one_pos)
      (V.errorTrace_nonneg e s one_pos)))

/-- The unnormalized risk covers the scores after smoothing and
the two complementary estimation errors at unit variance. -/
theorem warming_budget (ha : a ^ 2 = g) (hn : 0 < (n : ℝ)) (ht : 1 ≤ t) :
    let e := u.rankBasis g
    let s := u.rankAxes v a g
    let U := u.mul (√g)
    let V := v.mul (√g)
    U.activeTrace e s t + V.activeTrace e sᶜ t +
      (U.errorTrace e sᶜ 1 + V.errorTrace e s 1) ≤ n * u.rankRisk v a g := by
  intro e s U V
  rw [← u.rank_risk_eq v ha hn]
  exact add_le_add_left (add_le_add (U.activeTrace_le e s ht) (V.activeTrace_le e sᶜ ht)) _

private theorem scale_warm {x y R I J : ℝ}
    (hg : 1 / 4 ≤ g) (hg' : g < 1) (hn : 0 < (n : ℝ)) (ht : 2 ≤ t)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hR : x + y ≤ R)
    (hC : R ≤ n * (rankFactor g * u.gap v a b g))
    (hI : I + J ≤ n * u.gap v a b g)
    (h₁ : (1 - √g) * (y + √g * (1 - 1 / t) * x) ≤ I + 4 * (√(1 / √g) * R / √t))
    (h₂ : (1 - √g) * (x + √g * (1 - 1 / t) * y) ≤ J + 4 * (√(1 / √g) * R / √t)) :
    (1 - g) * ((x + y) / n) ≤ (1 + warmFactor g / √t) * u.gap v a b g := by
  have hg₀ : 0 < g := by linarith
  have hs : 0 < √g := sqrt_pos.mpr hg₀
  have hs' : √g ≤ 1 := sqrt_le_one.mpr hg'.le
  have hR' := (add_nonneg hx hy).trans hR
  have he : √(1 / √g) * R / √t ≤ Heated.error (√g) t R := by
    unfold Heated.error
    gcongr
    norm_num
  have hu : R ≤ rankFactor g * (n * u.gap v a b g) := hC.trans_eq (by ring)
  have hh := combine_warm ht hs hs' (sq_sqrt hg₀.le) hx hy hR hu hI
    (h₁.trans (add_le_add_right (mul_le_mul_of_nonneg_left he (by norm_num)) _))
    (h₂.trans (add_le_add_right (mul_le_mul_of_nonneg_left he (by norm_num)) _))
  rw [← mul_div_assoc, div_le_iff₀ hn]
  exact hh.trans_eq (by unfold warmFactor; ring)

theorem active_unit (ha : a ^ 2 = g) (hb : b ^ 2 = g) (hg : 1 / 4 ≤ g)
    (hg' : g < 1) (hn : 0 < (n : ℝ)) :
    u.activePair v a g 1 ≤ rankFactor g * u.gap v a b g :=
  (u.activePair_le_risk v ha hn le_rfl).trans (u.rank_control v ha hb hg hg' hn).1

section Orders

variable (e : OrthonormalBasis (Fin n) ℝ (Space n)) (s r : Finset (Fin n))

private def tested (θ t R I : ℝ) : Prop :=
  u.activeTrace e s t ≤ R → v.errorTrace e s 1 ≤ R →
  v.activeTrace e r t ≤ R → u.errorTrace e r 1 ≤ R →
  (1 - θ) * (v.activeTrace e r t + θ * (1 - 1 / t) * u.activeTrace e s t) ≤
    2 * I + 4 * (√(1 / θ) * R / √t)

/-- A reflected word has exactly the same projected energies, both for
the score and for the error in estimating the signal. -/
private theorem remove_sign {R I : ℝ} (ha : a ^ 2 = g) (ht : 2 ≤ t)
    (budget : (u.mul (√g)).activeTrace e s t + (v.mul (√g)).activeTrace e r t +
      ((u.mul (√g)).errorTrace e r 1 + (v.mul (√g)).errorTrace e s 1) ≤ R)
    (h : tested (u.mul (√g)) (v.mul (-a)) e s r (√g) t R I) :
    (1 - √g) * ((v.mul (√g)).activeTrace e r t +
      √g * (1 - 1 / t) * (u.mul (√g)).activeTrace e s t) ≤
      2 * I + 4 * (√(1 / √g) * R / √t) := by
  have he : (-a) ^ 2 = √g ^ 2 := by rw [neg_sq, ha, sq_sqrt (ha ▸ sq_nonneg a)]
  unfold tested at h
  rw [v.activeTrace_mul_eq e r he (by linarith : 0 < t),
    v.errorTrace_mul_eq e s he one_pos] at h
  have h₁ := (u.mul (√g)).activeTrace_nonneg e s t
  have h₂ := (v.mul (√g)).activeTrace_nonneg e r t
  have h₃ := (u.mul (√g)).errorTrace_nonneg e r one_pos
  have h₄ := (v.mul (√g)).errorTrace_nonneg e s one_pos
  apply h <;> linarith only [budget, h₁, h₂, h₃, h₄]

end Orders

private theorem center_tested (e : OrthonormalBasis (Fin n) ℝ (Space n))
    (s r : Finset (Fin n)) (a R : ℝ)
    (hg : 1 / 4 ≤ g) (hg' : g < 1) (ht : 2 ≤ t) :
    let M := SharedNoise.centerLaw u v a g
    tested (u.mul (√g)) (v.mul (-a)) e s r (√g) t R (klDiv M (M.fst.prod M.snd)).toReal := by
  intro M hu hv hv' hu'
  have hg₀ := sqrt_pos.mpr (show 0 < g by linarith)
  have hg₁ : √g < 1 := by nlinarith [sq_sqrt (show 0 ≤ g by linarith)]
  have he := HeatLaw.info_center u v a g
  dsimp only at he
  have hf := (SharedNoise.center_shared u v a hg hg'.le).1
  simp only [errorTrace, one_pow, one_mul] at hv hu'
  unfold M
  rw [← he]
  exact HeatLaw.lower (u.mul (√g)) (v.mul (-a)) e s r hg₀ hg₁ ht hu hv hv' hu' (he.trans_ne hf)

/-- Both receiver orders use the same basis and complementary sets
selected at unit variance. The estimate holds uniformly for all t ≥ 2. -/
theorem warming (ha : a ^ 2 = g) (hb : b ^ 2 = g) (hg : 1 / 4 ≤ g)
    (hg' : g < 1) (hn : 0 < (n : ℝ)) (ht : 2 ≤ t) :
    (1 - g) * u.activePair v a g t ≤ (1 + warmFactor g / √t) * u.gap v a b g := by
  let e := u.rankBasis g
  let s := u.rankAxes v a g
  let U := u.mul (√g)
  let V := v.mul (√g)
  have hc := u.warming_budget v ha hn (show 1 ≤ t by linarith)
  have hx := U.activeTrace_nonneg e s t
  have hy := V.activeTrace_nonneg e sᶜ t
  have hr := (le_add_of_nonneg_right
    (add_nonneg (U.errorTrace_nonneg e sᶜ one_pos) (V.errorTrace_nonneg e s one_pos))).trans hc
  have hm := mul_le_mul_of_nonneg_left (u.rank_control v ha hb hg hg' hn).1 hn.le
  have h₁ := u.center_tested v e s sᶜ a (n * u.rankRisk v a g) hg hg' ht
  have h₂ := v.center_tested u e sᶜ s b (n * u.rankRisk v a g) hg hg' ht
  have h₁' := remove_sign u v e s sᶜ ha ht hc h₁
  have h₂' := remove_sign v u e sᶜ s hb ht (by
    rw [add_comm (V.activeTrace e sᶜ t), add_comm (V.errorTrace e s 1)]
    exact hc) h₂
  exact scale_warm u v hg hg' hn ht hx hy hr hm (u.center_budget v ha hb hg hg' hn) h₁' h₂'

end Letters.Sender
