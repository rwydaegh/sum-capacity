import Letters.BoostLong
import Letters.SharpCapacity

/-! Proposition 3 at each fixed exponent and real limits for the
long and short letters. Both scalar phases and the marked phase fit
under the same length cap N. -/

noncomputable section

namespace Letters.Channel

open Filter Averaging Comparison Price Admission

variable {a b g : ℝ} {K : ℕ}

private theorem scalar_phase {p q : ℝ} {n : ℕ} {r : Rows} (hn : 0 < n)
    (h : ∃ x y : Input 1, x.power = p ∧ y.power = q ∧ rows a b x y = r) :
    ∃ s ∈ laws a b n, Feasible s p q ∧ Covers (average s) r := by
  obtain ⟨x, y, hx, hy, hr⟩ := h
  refine ⟨_, single_mem a b x y Nat.one_pos hn,
    (single_feasible ..).mpr ⟨hx.le, hy.le⟩, ?_⟩
  rw [single_average, hr]
  exact ⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩

/-- The estimate with an arbitrary tolerance applies to the constrained
sum H_N before taking any supremum over letter lengths. -/
theorem long_estimate_of_three (ha : a^2 = g) (hb : b^2 = g) (hg : 0 < g) (hg1 : g < 1)
    (hK : 3 ≤ K) :
    upper (fun N => P K N * (ref g (P K N) (Q K N) -
      H (laws a b N) (P K N) (Q K N)))
      (A g / 4 + α g * m₀ g * (1 + L g * (1 - 1 / ((K : ℝ) - 1)))) := by
  intro ε hε
  filter_upwards [BoostLong.witness ha hb hg hg1 hK ε hε, eventually_gt_atTop 0]
    with N hw hn
  obtain ⟨hq, hqp, θ, v, u, r, h, _, hu, hpu, hcu, hr, he⟩ := hw
  have hQ := zero_lt_one.trans_le hq
  have hP := hQ.trans_le hqp
  obtain ⟨s, hs, hps, hcs⟩ := scalar_phase hn (GaussianInputs.base ha hb _ _ hP hQ)
  obtain ⟨t, ht, hpt, hct⟩ := scalar_phase hn (GaussianInputs.rev ha hb hg1 _ _ hP hQ)
  have hsum : r.sum ≤ H (laws a b N) (P K N) (Q K N) := by
    refine le_csSup (bddAbove a b N _ _) ⟨r.pair, subset_closure ?_, r.pair_sum⟩
    exact ⟨_, h.mem hs ht hu, h.feasible hps hpt hpu, r, transfer (h.covers hcs hct hcu) hr, rfl⟩
  refine (mul_le_mul_of_nonneg_left (sub_le_sub_left hsum _) hP.le).trans (he.trans_eq ?_)
  rw [gain_eq hg hg1, C]
  ring

/-- Proposition 3. The limit superior is over integer N for each
integer K at least three, with either sign of each cross coefficient. -/
theorem long_limsup (ha : a^2 = g) (hb : b^2 = g) (hg : 1/4 ≤ g) (hg1 : g < 1)
    (hK : 3 ≤ K) :
    limsup (fun N => P K N * (ref g (P K N) (Q K N) -
      H (laws a b N) (P K N) (Q K N))) atTop ≤
      A g / 4 + α g * m₀ g * (1 + L g * (1 - 1 / ((K : ℝ) - 1))) := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  refine limsup_le_of_le ?_ (long_estimate_of_three ha hb (by linarith) hg1 hK ε hε)
  apply isCoboundedUnder_le_of_eventually_le _ (x := 0)
  filter_upwards [eventually_gt_atTop 0] with N hn
  have hp : 0 ≤ P K N := by unfold P; positivity
  have hq : 0 ≤ Q K N := by unfold Q; positivity
  exact mul_nonneg hp (sub_nonneg.mpr (reference_bound ha hb hg hg1.le hp hq hn))

private theorem lower_liminf {f : ℕ → ℝ} {u b : ℝ} (hf : lower f u)
    (hb : ∀ᶠ n in atTop, f n ≤ b) : u ≤ liminf f atTop := by
  have h : IsBoundedUnder (· ≤ ·) atTop f := ⟨b, hb⟩
  refine le_of_forall_pos_le_add fun ε hε => ?_
  exact sub_le_iff_le_add.mp (le_liminf_of_le h.isCoboundedUnder_ge (hf ε hε))

/-- The two Gaussian phases give a common finite upper bound on the
normalized loss, so the real limit inferior is well defined. -/
private theorem short_capped (ha : a^2 = g) (hb : b^2 = g) (hg : 0 < g) (hg1 : g < 1)
    (hK : 3 ≤ K) {d N : ℕ} (hd : 0 < d) (hn : 0 < N) :
    P K N * (ref g (P K N) (Q K N) - H (laws a b d) (P K N) (Q K N)) ≤
      Sharp.lossConstant g := by
  have hp : 0 < P K N := by unfold P; positivity
  have hq : 0 ≤ Q K N := by unfold Q; positivity
  have hqp : Q K N ≤ P K N := by
    rw [Scaling.pq hK]
    exact le_mul_of_one_le_left hq (by exact_mod_cast hn)
  have hc := Sharp.lossConstant_pos hg hg1
  refine (mul_le_mul_of_nonneg_left (Sharp.reference_loss ha hb hg hg1 hd hp.le hq hqp)
    hp.le).trans ?_
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
  linarith only [hc]

/-- Proposition 6, with a real limit inferior over the block length. -/
theorem short_liminf (ha : a^2 = g) (hb : b^2 = g) (hg : 1/4 ≤ g) (hg1 : g < 1) :
    ∀ᶠ K : ℕ in atTop, ∀ d : ℕ, 0 < d → 128*d ≤ K →
      C g / (1 + ((K : ℝ)^3)⁻¹) ≤ liminf (fun N => P K N *
        (ref g (P K N) (Q K N) - H (laws a b d) (P K N) (Q K N))) atTop := by
  filter_upwards [short_bound ha hb hg hg1, eventually_ge_atTop 3] with K h hk
  intro d hd hdk
  refine lower_liminf (b := Sharp.lossConstant g) (h d hd hdk) ?_
  filter_upwards [eventually_gt_atTop 0] with N hn
  exact short_capped ha hb (by linarith) hg1 hk hd hn

/-- Theorem 1. The dimension cap d is fixed before the limit over N.
The threshold for the exponent is uniform over all permitted caps. -/
theorem quantitative_liminf (ha : a^2 = g) (hb : b^2 = g) (hg : 1/4 ≤ g) (hg1 : g < 1) :
    ∀ᶠ K : ℕ in atTop, ∀ d : ℕ, 0 < d → 128*d ≤ K →
      (1-g)^2*(1+g)/(8*g^3*K) ≤ liminf (fun N => P K N *
        (H (laws a b N) (P K N) (Q K N) - H (laws a b d) (P K N) (Q K N))) atTop := by
  filter_upwards [quantitative_gap ha hb hg hg1, eventually_ge_atTop 3] with K h hk
  intro d hd hdk
  refine lower_liminf (b := Sharp.lossConstant g) (h d hd hdk) ?_
  filter_upwards [eventually_gt_atTop 0] with N hn
  have hp : 0 ≤ P K N := by unfold P; positivity
  have hq : 0 ≤ Q K N := by unfold Q; positivity
  have hu := reference_bound ha hb hg hg1.le hp hq hn
  exact (mul_le_mul_of_nonneg_left (sub_le_sub hu le_rfl) hp).trans
    (short_capped ha hb (by linarith) hg1 hk hd hn)

end Letters.Channel

