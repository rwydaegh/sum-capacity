import Letters.SharpCapacity
import Letters.RealPowers
import Letters.BoostLong
import Letters.ScaledShort
import Mathlib.Analysis.Asymptotics.Theta

/-! The largest loss at each sufficiently large real first power.
Both powers are multiplied by the same factor to fill the gaps between
consecutive integer powers. Uniformity in this factor permits the choice
of a different smaller power at every real budget. -/

noncomputable section

namespace Letters.Sharp

open Filter Comparison Price Channel Separation

variable {a b g p q : ℝ} {d k : ℕ}

/-- A uniform interval of scaling factors on which conversion from the
old power normalization to the new one costs at most one more tolerance.
The leading constant u need not be positive. -/
theorem scale_window (hg : 0 < g) (u : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ α : ℝ, 0 < α ∧ α ≤ 1 ∧ ∀ l : ℝ, 1 ≤ l → l ≤ 1 + α →
      l * (u + ε + (l - 1) / g) ≤ u + 2 * ε := by
  let B := |u + ε| + 2 / g
  have hB : 0 < B := by unfold B; positivity
  refine ⟨min 1 (ε / B), lt_min one_pos (div_pos hε hB), min_le_left .., ?_⟩
  intro l hl hu
  have h := le_min_iff.mp (show l - 1 ≤ min 1 (ε / B) by linarith only [hu])
  have ht := (le_div_iff₀ hB).mp h.2
  have hc : u + ε + l / g ≤ B :=
    add_le_add (le_abs_self _) (div_le_div_of_nonneg_right (by linarith only [h.1]) hg.le)
  calc
    _ = u + ε + (l - 1) * (u + ε + l / g) := by ring
    _ ≤ u + ε + ε := by
      exact add_le_add_right ((mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr hl)).trans ht) _
    _ = _ := by ring

/-- Both estimates use the same reference value at the scaled powers.
The factor l in the long-letter estimate converts the old normalization
to the new one before subtraction. -/
private theorem difference {l P U h c ε A B G : ℝ} (hl : 1 ≤ l)
    (hw : l * (B + ε + (l - 1) / g) ≤ B + 2 * ε)
    (hs : A - ε ≤ l * P * (U - h))
    (hc : P * (U - c) ≤ B + ε + (l - 1) / g)
    (hg : G ≤ A - B) :
    G - 3 * ε ≤ l * P * (c - h) := by
  have hu := (mul_le_mul_of_nonneg_left hc (zero_le_one.trans hl)).trans hw
  linarith only [hu, hs, hg]

/-- Every admissible smaller power supplies a lower bound for the
supremum in the theorem. The uniform upper bound proves boundedness. -/
theorem le_largestLoss (ha : a ^ 2 = g) (hb : b ^ 2 = g)
    (hg : 1 / 4 ≤ g) (hg1 : g < 1) (hd : 0 < d) (hq : q ∈ Set.Icc 0 p) :
    Operational.sumCapacity a b p q - value (laws a b) d p q ≤ largestLoss a b d p := by
  unfold largestLoss
  refine le_csSup ⟨lossConstant g / (1 + p), ?_⟩ ⟨q, hq, rfl⟩
  rintro _ ⟨z, hz, rfl⟩
  exact capacity_loss ha hb hg hg1 hd (hq.1.trans hq.2) hz.1 hz.2

/-- For each sufficiently large exponent the same leading coefficient
works at every sufficiently large real first power. The second power is
allowed to depend on that first power. -/
theorem real_witness (ha : a ^ 2 = g) (hb : b ^ 2 = g)
    (hg : 1 / 4 ≤ g) (hg1 : g < 1) :
    ∀ᶠ k : ℕ in atTop, ∀ d : ℕ, 0 < d → 128 * d ≤ k → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ p : ℝ in atTop, ∃ q ∈ Set.Ioc (0 : ℝ) p,
        gain g / k - ε ≤ p * (Operational.sumCapacity a b p q - value (laws a b) d p q) := by
  have hg0 : 0 < g := by linarith
  have hb₀ := gain_pos hg0 hg1
  have hlim := tendsto_natCast_atTop_atTop (R := ℝ)
  have hlong := BoostLong.estimate ha hb hg0 hg1
  unfold BoostLong.Estimate at hlong
  filter_upwards [hlong, scaled_short_bound ha hb hg hg1, eventually_ge_atTop 3,
    hlim.eventually (eventually_ge_atTop (C g / gain g))] with k hl hs hk hc
  have hk' : 1 < (k : ℝ) := by exact_mod_cast (show 1 < k by omega)
  have hmargin : gain g / k ≤ C g / (1 + η k) - (C g - gain g / ((k : ℝ) - 1)) := by
    apply subtract hb₀ hk'
    rw [mul_comm]
    exact (div_le_iff₀ hb₀).mp hc
  intro d hd hdk ε hε
  have he : 0 < ε / 3 := by positivity
  obtain ⟨α, hα, hα', hwindow⟩ :=
    scale_window hg0 (C g - gain g / ((k : ℝ) - 1)) he
  apply eventually_real_of_scaled (show 0 < k by omega) hα
  filter_upwards [hl (ε / 3) he, hs d hd hdk (ε / 3) he, eventually_ge_atTop 1]
    with N hn hn' hN
  intro l hl₁ hl₂
  have hl0 := zero_lt_one.trans_le hl₁
  have hlt : l ≤ 2 := by linarith only [hα', hl₂]
  have hN0 : 0 < N := hN
  have hQ : 0 < Q k N := by unfold Q; positivity
  have hqp : Q k N ≤ P k N := by
    rw [Scaling.pq hk]
    exact le_mul_of_one_le_left hQ.le (by exact_mod_cast hN)
  refine ⟨l * Q k N, ⟨mul_pos hl0 hQ, mul_le_mul_of_nonneg_left hqp hl0.le⟩, ?_⟩
  have hl' := hn (l - 1) (sub_nonneg.mpr hl₁) (by linarith only [hlt])
  rw [show 1 + (l - 1) = l by ring] at hl'
  have hu := difference hl₁ (hwindow l hl₁ hl₂) (hn' l ⟨hl₁, hlt⟩) hl' hmargin
  rwa [show 3 * (ε / 3) = ε by ring] at hu

/-- Both constants are chosen before the real budget tends to infinity.
The upper constant is uniform even in the letter length cap. -/
theorem two_sided (ha : a ^ 2 = g) (hb : b ^ 2 = g)
    (hg : 1 / 4 ≤ g) (hg1 : g < 1) (hd : 0 < d) :
    ∃ c : ℝ, 0 < c ∧ 0 < lossConstant g ∧ ∀ᶠ p : ℝ in atTop,
      c / p ≤ largestLoss a b d p ∧ largestLoss a b d p ≤ lossConstant g / p := by
  obtain ⟨k, hk, hw⟩ :=
    ((eventually_ge_atTop (128 * d)).and (real_witness ha hb hg hg1)).exists
  have hk0 : 0 < k := lt_of_lt_of_le (by positivity) hk
  have hg0 : 0 < g := by linarith
  have hn := gain_pos hg0 hg1
  have hc := lossConstant_pos hg0 hg1
  have he : 0 < gain g / k / 2 := by positivity
  refine ⟨_, he, hc, ?_⟩
  filter_upwards [eventually_gt_atTop 0, hw d hd hk _ he] with p hp h
  obtain ⟨q, hq, hl⟩ := h
  refine ⟨?_, (largestLoss_le ha hb hg hg1 hd hp.le).trans
    (div_le_div_of_nonneg_left hc.le hp (by linarith))⟩
  refine le_trans ?_ (le_largestLoss ha hb hg hg1 hd ⟨hq.1.le, hq.2⟩)
  rw [div_le_iff₀ hp, mul_comm _ p]
  linarith only [hl]

/-- Theorem 9. The supremum over all smaller powers loses exactly
inverse order in the larger power for every fixed length cap. -/
theorem sharp (ha : a ^ 2 = g) (hb : b ^ 2 = g)
    (hg : 1 / 4 ≤ g) (hg1 : g < 1) (hd : 0 < d) :
    Asymptotics.IsTheta atTop (largestLoss a b d) (fun p : ℝ => 1 / p) := by
  obtain ⟨c, hc, _, h⟩ := two_sided ha hb hg hg1 hd
  constructor
  · refine Asymptotics.isBigO_iff.mpr ⟨lossConstant g, ?_⟩
    filter_upwards [h, eventually_gt_atTop 0] with p hp hp0
    have hn : 0 ≤ largestLoss a b d p := le_trans (by positivity) hp.1
    rw [Real.norm_of_nonneg hn, Real.norm_of_nonneg (by positivity : 0 ≤ 1 / p), mul_one_div]
    exact hp.2
  · refine Asymptotics.isBigO_iff.mpr ⟨c⁻¹, ?_⟩
    filter_upwards [h, eventually_gt_atTop 0] with p hp hp0
    have hn : 0 ≤ largestLoss a b d p := le_trans (by positivity) hp.1
    rw [Real.norm_of_nonneg hn, Real.norm_of_nonneg (by positivity : 0 ≤ 1 / p),
      ← div_eq_inv_mul, le_div_iff₀ hc, mul_comm, mul_one_div]
    exact hp.1

end Letters.Sharp

