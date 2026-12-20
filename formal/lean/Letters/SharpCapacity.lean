import Letters.Capacity
import Letters.ChannelValid
import Letters.GaussianInputs
import Letters.CombineChannel

/-! A finite-power upper bound on the loss from restricting the length
of Han–Kobayashi letters. Two scalar Gaussian states achieve the bound
when the smaller power is large. One active sender suffices otherwise. -/

noncomputable section

namespace Letters.Sharp

open Real Price Channel Averaging Separation

variable {a b g P Q x : ℝ} {d : ℕ}

/-- Sender one has private power x. Sender two has only a common layer. -/
def phase (g P Q x : ℝ) : Rows := GaussianRows.rows g P Q x 0

theorem phase_S (g P Q x : ℝ) : (phase g P Q x).S = log (B₁ g P Q) := by
  simp [Rows.S, phase, GaussianRows.rows, GaussianRows.f, B₁]

theorem phase_T (hg : 0 < g) (hx : 0 ≤ x) (P Q : ℝ) :
    (phase g P Q x).T = log (B₂ g P Q) + V g x := by
  simp only [Rows.T, phase, GaussianRows.rows, GaussianRows.f, B₂, V,
    log_div (by positivity : 1 + x ≠ 0) (by positivity : 1 + g * x ≠ 0), add_zero,
    mul_zero, log_one]
  rw [show 1 + Q + g * P = 1 + g * P + Q by ring]
  ring

theorem phase_t (hg : 0 < g) (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hx : 0 ≤ x) :
    (phase g P Q x).t = Two.t g P Q x := by
  rw [Rows.t, phase_T hg hx, phase_S, Two.t, log_div (by unfold B₂; positivity)
    (by unfold B₁; positivity)]
  ring

theorem phase_z (hg : 0 < g) (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hx : 0 ≤ x) :
    (phase g P Q x).z = Two.z g P Q x := by
  rw [Rows.z, phase_S, Two.z, B₁, log_div (by positivity) (by positivity),
    log_div (by positivity) (by positivity)]
  simp only [Rows.D, phase, GaussianRows.rows, GaussianRows.f, add_zero, mul_zero, log_one]
  ring

theorem phase_B (hg : 0 < g) (hx : 0 ≤ x) (P Q : ℝ) :
    (phase g P Q x).B = 4 * U g P Q - (L g - V g x) := by
  rw [Rows.B, phase_S, phase_T hg hx, U]
  ring

theorem reverse_B (hg : 0 < g) (hQ : 0 ≤ Q) (P : ℝ) :
    (GaussianRows.rev g P Q).B = 4 * U g P Q - (L g - V g (g * Q)) := by
  rw [Rows.B, GaussianRows.reversed_S hg P hQ, GaussianRows.reversed_T, U]
  ring

private theorem blend_t (w : ℝ) (r s : Rows) :
    (Rows.blend w 0 r s r).t = w * s.t + (1 - w) * r.t := by
  unfold Rows.t Rows.T Rows.S Rows.blend Phases.mix
  dsimp only
  ring

private theorem blend_z (w : ℝ) (r s : Rows) :
    (Rows.blend w 0 r s r).z = w * s.z + (1 - w) * r.z := by
  unfold Rows.z Rows.D Rows.S Rows.blend Phases.mix
  dsimp only
  ring

private theorem scalar_scheme (ha : a ^ 2 = g) (hb : b ^ 2 = g) (hd : 0 < d)
    {r s : ℝ} (hr : 0 ≤ r) (hrP : r ≤ P) (hs : 0 ≤ s) (hsQ : s ≤ Q) :
    ∃ c ∈ laws a b d, Feasible c P Q ∧ average c = GaussianRows.rows g P Q r s := by
  obtain ⟨i, j, he, hi, hj⟩ := GaussianInputs.realize Nat.one_pos ha hb hr hrP hs hsQ
  exact ⟨_, single_mem a b i j Nat.one_pos hd,
    (single_feasible ..).mpr ⟨hi.le, hj.le⟩, (single_average ..).trans he⟩

/-- Two active scalar phases. The three-slot public mixture has zero
mass in its last slot. The rates are chosen only after averaging. -/
theorem two_phases (ha : a ^ 2 = g) (hb : b ^ 2 = g) (hg : 0 < g) (hg1 : g < 1)
    (hd : 0 < d) (hq : 72 / g ^ 4 ≤ Q) (hp : Q ≤ P) :
    ∃ z ∈ region (laws a b d) P Q,
      4 * (U g P Q - (z.1 + z.2)) ≤ Two.coeff g / (1 + P) := by
  have hQ := (Two.threshold hg hg1 hq hp).1
  have hP := hQ.trans_le hp
  obtain ⟨x, hx, w, hw, ht, hz, hl⟩ := Two.balanced_loss hg hg1 hq hp
  have hx0 := (mul_pos (Two.ε_bounds hg hg1).1 hP).le.trans hx.1
  obtain ⟨s, hs, hsf, hsa⟩ := scalar_scheme ha hb hd hx0 hx.2.le le_rfl hQ.le
  obtain ⟨t, htm, htf, hta⟩ := scalar_scheme ha hb hd le_rfl hP.le
    (mul_nonneg hg.le hQ.le) (mul_le_of_le_one_left hQ.le hg1.le)
  change average s = phase g P Q x at hsa
  change average t = GaussianRows.rev g P Q at hta
  have hw' : Shares w 0 := ⟨by linarith only [hw.2], hw.1.le, by simp⟩
  let c := hw'.scheme s t s
  have hc : average c = Rows.blend w 0 (phase g P Q x) (GaussianRows.rev g P Q)
      (phase g P Q x) := by unfold c; rw [hw'.average_eq, hsa, hta]
  have hST : (average c).S = (average c).T := by
    have he : (average c).t = 0 := by
      rw [hc, blend_t, phase_t hg hP.le hQ.le hx0, GaussianRows.reversed_t hg hP.le hQ.le, ht]
    exact (sub_eq_zero.mp he).symm
  have hTD : (average c).T = (average c).D := by
    have he : (average c).z = 0 := by
      rw [hc, blend_z, phase_z hg hP.le hQ.le hx0, GaussianRows.reversed_z hg hP.le hQ.le, hz]
    exact hST.symm.trans (sub_eq_zero.mp he).symm
  obtain ⟨z, hm, he⟩ := Channel.common_corner a b (hw'.mem hs htm hs)
    (hw'.feasible hsf htf hsf) hST hTD
  refine ⟨z, hm, ?_⟩
  change z.1 + z.2 = (average c).B / 4 at he
  rw [he, hc, Rows.blend_B, phase_B hg hx0, reverse_B hg hQ.le, Phases.mix]
  linarith only [hl]

/-- At small second powers use a single scalar private Gaussian and
a silent second sender. The allowed budget Q can be zero. -/
theorem solo (ha : a ^ 2 = g) (hb : b ^ 2 = g) (hd : 0 < d) (hp : 0 ≤ P) (hq : 0 ≤ Q) :
    (log (1 + P) / 2, 0) ∈ region (laws a b d) P Q := by
  obtain ⟨s, hs, hf, he⟩ := scalar_scheme ha hb hd hp le_rfl (le_refl (0 : ℝ)) le_rfl
  have hlog := log_nonneg (show 1 ≤ 1 + P by linarith)
  refine ⟨s, hs, ⟨hf.1, hf.2.trans hq⟩, ⟨log (1 + P), 0, 0, 0⟩, ?_, ?_⟩
  · rw [he]
    constructor
    · exact ⟨hlog, le_rfl, le_rfl, le_rfl⟩
    all_goals simp [GaussianRows.rows, GaussianRows.f]
  · simp [Rates.pair]

/-- The reference also bounds operational capacity on the axes, where
the converse applies without invoking a positive-power coding theorem. -/
theorem capacity_le (ha : a ^ 2 = g) (hb : b ^ 2 = g) (hg : 1 / 4 ≤ g)
    (hg1 : g < 1) (hp : 0 ≤ P) (hq : 0 ≤ Q) :
    Operational.sumCapacity a b P Q ≤ U g P Q := by
  refine (Operational.converse a b hp hq).trans (ciSup_le fun k => ?_)
  cases k with
  | zero =>
    have he : region (laws a b 0) P Q = ∅ :=
      Set.eq_empty_of_forall_notMem (fun z hz => Operational.no_zero_length a b z hz)
    rw [H, he, closure_empty, Set.image_empty, Real.sSup_empty]
    have hg0 : 0 < g := by linarith
    have h₁ : 0 ≤ log (B₁ g P Q) := log_nonneg (by unfold B₁; nlinarith)
    have h₂ : 0 ≤ log (B₂ g P Q) := log_nonneg (by unfold B₂; nlinarith)
    exact div_nonneg (add_nonneg (add_nonneg h₁ h₂) (L_pos hg0 hg1).le) (by norm_num)
  | succ k => exact reference_bound ha hb hg hg1.le hp hq (Nat.succ_pos k)

def smallCoeff (g : ℝ) : ℝ := g * (72 / g ^ 4) + (1 - g + 72 / g ^ 4) / g

def lossConstant (g : ℝ) := max (smallCoeff g) (Two.coeff g) / 4

theorem lossConstant_pos (hg : 0 < g) (hg1 : g < 1) : 0 < lossConstant g := by
  have hs : 0 < smallCoeff g := by
    have hh := sub_pos.mpr hg1
    unfold smallCoeff
    positivity
  exact div_pos (lt_of_lt_of_le hs (le_max_left _ _)) (by norm_num)

/-- A finite-power lower bound on the letter sum. The constant depends only
on the common squared gain and is independent of the dimension cap. -/
theorem reference_loss (ha : a ^ 2 = g) (hb : b ^ 2 = g) (hg : 0 < g) (hg1 : g < 1)
    (hd : 0 < d) (hp : 0 ≤ P) (hq : 0 ≤ Q) (hqp : Q ≤ P) :
    U g P Q - value (laws a b) d P Q ≤ lossConstant g / (1 + P) := by
  have h : ∃ z ∈ region (laws a b d) P Q,
      4 * (U g P Q - (z.1 + z.2)) ≤ max (smallCoeff g) (Two.coeff g) / (1 + P) := by
    rcases le_total (72 / g ^ 4) Q with hl | hl
    · obtain ⟨z, hz, he⟩ := two_phases ha hb hg hg1 hd hl hqp
      exact ⟨z, hz, he.trans (div_le_div_of_nonneg_right (le_max_right ..) (by positivity))⟩
    · refine ⟨_, solo ha hb hd hp hq, ?_⟩
      change 4 * (U g P Q - (log (1 + P) / 2 + 0)) ≤ _
      rw [add_zero]
      refine (one_sender hg hp hq).trans (div_le_div_of_nonneg_right ?_ (by positivity))
      refine le_trans ?_ (le_max_left ..)
      exact add_le_add (mul_le_mul_of_nonneg_left hl hg.le)
        (div_le_div_of_nonneg_right (add_le_add_right hl _) hg.le)
  obtain ⟨z, hz, he⟩ := h
  have hz' : z.1 + z.2 ≤ value (laws a b) d P Q :=
    le_csSup (Channel.bddAbove a b d P Q) ⟨z, subset_closure hz, rfl⟩
  have hdv : lossConstant g / (1 + P) =
      (max (smallCoeff g) (Two.coeff g) / (1 + P)) / 4 := by
    unfold lossConstant
    ring
  rw [hdv]
  linarith only [hz', he]

/-- The upper half of the sharp power law. In fact the finite-power
bound has denominator 1 + P and one constant works for every d. -/
theorem capacity_loss (ha : a ^ 2 = g) (hb : b ^ 2 = g) (hg : 1 / 4 ≤ g) (hg1 : g < 1)
    (hd : 0 < d) (hp : 0 ≤ P) (hq : 0 ≤ Q) (hqp : Q ≤ P) :
    Operational.sumCapacity a b P Q - value (laws a b) d P Q ≤ lossConstant g / (1 + P) :=
  (sub_le_sub (capacity_le ha hb hg hg1 hp hq) le_rfl).trans
    (reference_loss ha hb (by linarith) hg1 hd hp hq hqp)

theorem upper (ha : a ^ 2 = g) (hb : b ^ 2 = g) (hg : 1 / 4 ≤ g) (hg1 : g < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ d : ℕ, 0 < d → ∀ P : ℝ, 0 < P → ∀ Q ∈ Set.Icc (0 : ℝ) P,
      Operational.sumCapacity a b P Q - value (laws a b) d P Q ≤ C / P := by
  have hc := lossConstant_pos (show 0 < g by linarith) hg1
  refine ⟨lossConstant g, hc, ?_⟩
  intro k hk p hp q hq
  exact (capacity_loss ha hb hg hg1 hk hp.le hq.1 hq.2).trans
    (div_le_div_of_nonneg_left hc.le hp (by linarith))

def largestLoss (a b : ℝ) (d : ℕ) (P : ℝ) :=
  sSup ((fun q => Operational.sumCapacity a b P q - value (laws a b) d P q) '' Set.Icc 0 P)

theorem largestLoss_le (ha : a ^ 2 = g) (hb : b ^ 2 = g) (hg : 1 / 4 ≤ g) (hg1 : g < 1)
    (hd : 0 < d) (hp : 0 ≤ P) : largestLoss a b d P ≤ lossConstant g / (1 + P) := by
  refine csSup_le ((Set.nonempty_Icc.mpr hp).image _) ?_
  rintro _ ⟨q, hq, rfl⟩
  exact capacity_loss ha hb hg hg1 hd hp hq.1 hq.2

namespace Separate

open MeasureTheory Filter Letters.Localization OutputDivergence
open scoped Topology

/-- Slope controlling a deviation of size L/4 from the reference entropy.
The smaller of the two tangent slopes is used for both signs. -/
def slope (g : ℝ) := min (exp (L g / 4) - 1) (1 - exp (-(L g / 4)))

def penalty (g : ℝ) := (L g / 2) / (1 + (slope g)⁻¹ + 2 * Sender.rankError g)

theorem slope_pos (hg : 0 < g) (hg1 : g < 1) : 0 < slope g := by
  have hc := L_pos hg hg1
  exact lt_min (sub_pos.mpr (one_lt_exp_iff.mpr (by positivity)))
    (sub_pos.mpr (exp_lt_one_iff.mpr (by linarith)))

theorem penalty_pos (hg : 0 < g) (hg1 : g < 1) : 0 < penalty g := by
  have hc := L_pos hg hg1
  have hs := slope_pos hg hg1
  have hr := Sender.rankError_pos hg hg1
  unfold penalty
  positivity

private theorem tangent (z t : ℝ) :
    (exp t - 1) * (z - t) ≤ exp z - 1 - z := by
  have h := mul_le_mul_of_nonneg_left (add_one_le_exp (z - t)) (exp_pos t).le
  rw [← exp_add, show t + (z - t) = z by ring] at h
  linarith only [h, add_one_le_exp t]

private theorem deviation (hg : 0 < g) (hg1 : g < 1) {z e : ℝ}
    (he : exp z - 1 - z ≤ e) : |z| ≤ L g / 4 + (slope g)⁻¹ * e := by
  have hs := slope_pos hg hg1
  rw [← sub_le_iff_le_add', ← div_eq_inv_mul, le_div_iff₀ hs, mul_comm]
  rcases le_total |z| (L g / 4) with hz | hz
  · exact (mul_nonpos_of_nonneg_of_nonpos hs.le (sub_nonpos.mpr hz)).trans
      ((show 0 ≤ exp z - 1 - z by linarith only [add_one_le_exp z]).trans he)
  rcases le_total 0 z with h | h
  · have hb := mul_le_mul_of_nonneg_right (show slope g ≤ exp (L g / 4) - 1
      from min_le_left ..) (sub_nonneg.mpr hz)
    rw [abs_of_nonneg h] at hb ⊢
    exact hb.trans ((tangent z (L g / 4)).trans he)
  · have hb := mul_le_mul_of_nonneg_right (show slope g ≤ 1 - exp (-(L g / 4))
      from min_le_right ..) (sub_nonneg.mpr hz)
    rw [abs_of_nonpos h] at hb ⊢
    linarith only [hb, tangent z (-(L g / 4)), he]

private theorem output_deviation (hg : 0 < g) (hg1 : g < 1) (c : ℝ) (x y : Input 1)
    (hx : (∫ s, x.X s ∂x.μ) = 0) (hy : (∫ s, y.X s ∂y.μ) = 0)
    {B : ℝ} (hB : 0 < B) :
    |OutputDivergence.H c x y - log B| ≤ L g / 4 + (slope g)⁻¹ * loss c x y B := by
  apply deviation hg hg1
  have hp := x.power_nonneg
  have hq := y.power_nonneg
  have h := exp_le_exp.mpr (output_cap Nat.one_pos c x y hx hy)
  rw [exp_log (by positivity)] at h
  rw [exp_sub, exp_log hB]
  linarith only [div_le_div_of_nonneg_right h hB.le,
    (output_identity Nat.one_pos c x y hx hy hB).2]

/-- The two complementary scalar ranks are zero and one in some order.
This forces a large difference between the two private gains unless
the private gap itself is large. -/
private theorem scalar_rank (ha : a ^ 2 = g) (hb : b ^ 2 = g)
    (hg : 1 / 4 ≤ g) (hg1 : g < 1) (x y : Input 1)
    (hx : x.FiniteAlphabet) (hy : y.FiniteAlphabet) :
    L g ≤ |privateGain a b x y - privateGain b a y x| +
      2 * Sender.rankError g * gap g a b x y := by
  let u := x.sender hx.1 hx.2
  let v := y.sender hy.1 hy.2
  let k := (u.rankAxes v a g)ᶜ.card
  have hk : k ≤ 1 := by
    simpa only [k, Fintype.card_fin] using Finset.card_le_univ (u.rankAxes v a g)ᶜ
  have h := u.rank_difference v ha hb hg hg1 (by norm_num)
  change |u.gain v a b - v.gain u b a - (L g - 2 * L g * ((k : ℝ) / (1 : ℕ)))| ≤
    2 * Sender.rankError g * u.gap v a b g at h
  have hgap : u.gap v a b g = gap g a b x y := sender_gap g a b x y hx.1 hy.1 hx.2 hy.2
  rw [hgap, show u.gain v a b = _ from sender_gain a b x y hx.1 hy.1 hx.2 hy.2,
    show v.gain u b a = _ from sender_gain b a y x hy.1 hx.1 hy.2 hx.2, abs_le] at h
  rcases Nat.eq_zero_or_pos k with hk0 | hk0
  · rw [hk0, Nat.cast_zero, Nat.cast_one, zero_div, mul_zero, sub_zero] at h
    linarith only [h.1, le_abs_self (privateGain a b x y - privateGain b a y x)]
  · rw [show k = 1 by omega, Nat.cast_one, div_one, mul_one] at h
    linarith only [h.2, neg_le_abs (privateGain a b x y - privateGain b a y x)]

private theorem scalar_cost (hg : 0 < g) (hg1 : g < 1)
    {e f δ S T H K r s c A : ℝ} (he : 0 ≤ e) (hf : 0 ≤ f) (hδ : 0 ≤ δ)
    (hS : S = H + s) (hT : T = K + r) (ha : S + T = A - e - f - δ)
    (hH : |H - c| ≤ L g / 4 + (slope g)⁻¹ * e)
    (hK : |K - c| ≤ L g / 4 + (slope g)⁻¹ * f)
    (hr : L g ≤ |r - s| + 2 * Sender.rankError g * δ) :
    2 * min S T ≤ A - penalty g := by
  have hw : |r - s| ≤ |S - T| + |H - c| + |K - c| := by
    rw [abs_le]
    constructor <;> linarith only [hS, hT, le_abs_self (S - T), neg_le_abs (S - T),
      le_abs_self (H - c), neg_le_abs (H - c), le_abs_self (K - c), neg_le_abs (K - c)]
  have hid : A - 2 * min S T = |S - T| + e + f + δ := by
    rcases le_total S T with h | h
    · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
      linarith only [ha]
    · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
      linarith only [ha]
  have hs := inv_pos.mpr (slope_pos hg hg1)
  have hc := Sender.rankError_pos hg hg1
  apply le_sub_comm.mpr
  rw [penalty, div_le_iff₀ (by positivity), hid]
  linarith only [he, hf, hδ, hr, hw, hH, hK,
    mul_nonneg hs.le (add_nonneg (abs_nonneg (S - T)) hδ),
    mul_nonneg hc.le (add_nonneg (add_nonneg (abs_nonneg (S - T)) he) hf)]

private theorem finite_centered (ha : a ^ 2 = g) (hb : b ^ 2 = g)
    (hg : 1 / 4 ≤ g) (hg1 : g < 1) (hp : 0 ≤ P) (x y : Input 1)
    (hx : x.FiniteAlphabet) (hy : y.FiniteAlphabet)
    (hx0 : (∫ s, x.X s ∂x.μ) = 0) (hy0 : (∫ s, y.X s ∂y.μ) = 0) :
    2 * min (rows a b x y).S (rows a b x y).T ≤ Λ g P P x.power y.power - penalty g := by
  have hg0 : 0 < g := by linarith
  have hB : 0 < B₁ g P P := by unfold B₁; positivity
  have he := affine Nat.one_pos x y hx0 hy0 ha hb hp hp
  rw [show B₂ g P P = B₁ g P P by unfold B₂ B₁; ring] at he
  exact scalar_cost hg0 hg1 (loss_nonneg ..) (loss_nonneg ..)
    (PrivateLabels.gap_nonneg x y ha hb hg hg1.le Nat.one_pos)
    (S_eq a b x y) (T_eq a b x y) he
    (output_deviation hg0 hg1 a x y hx0 hy0 hB)
    (output_deviation hg0 hg1 b y x hy0 hx0 hB)
    (scalar_rank ha hb hg hg1 x y hx hy)

private theorem affine_mono (hg : 0 < g) (hp : 0 ≤ P)
    {p q p' q' : ℝ} (h : p ≤ p') (h' : q ≤ q') : Λ g P P p q ≤ Λ g P P p' q' := by
  obtain ⟨hu, hv⟩ := slopes_pos hg hp hp
  rw [affine_form, affine_form g P P p']
  exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left (sub_le_sub h le_rfl) hu.le))
    (mul_le_mul_of_nonneg_left (sub_le_sub h' le_rfl) hv.le)

/-- Both scalar sum constraints must hold in each state when decoding
separately. The strictly positive penalty is uniform in the input laws
and in the two state powers. -/
theorem state_bound (ha : a ^ 2 = g) (hb : b ^ 2 = g)
    (hg : 1 / 4 ≤ g) (hg1 : g < 1) (hp : 0 ≤ P) (x y : Input 1) :
    2 * min (rows a b x y).S (rows a b x y).T ≤ Λ g P P x.power y.power - penalty g := by
  obtain ⟨X, Y, hf, _, _, h₁, h₂⟩ := finite_approximation a b x y
  have hs := (h₁ false false).add (h₂ true true)
  have ht := (h₂ false false).add (h₁ true true)
  refine le_of_tendsto ((hs.min ht).const_mul 2) (Eventually.of_forall fun k => ?_)
  obtain ⟨hx, hy, hx', hy'⟩ := hf k
  have hX : (X k).centered.FiniteAlphabet :=
    ⟨(X k).centered_finite hx.1, (X k).centered_label_finite hx.2⟩
  have hY : (Y k).centered.FiniteAlphabet :=
    ⟨(Y k).centered_finite hy.1, (Y k).centered_label_finite hy.2⟩
  have he := finite_centered ha hb hg hg1 hp _ _ hX hY
    (X k).centered_mean (Y k).centered_mean
  rw [rows_centered] at he
  exact he.trans (sub_le_sub (affine_mono (by linarith) hp
    ((X k).centered_power_le.trans hx') ((Y k).centered_power_le.trans hy')) le_rfl)

/-- Each state has its own rate split, subject to all eight scalar
decoding inequalities in that state. Only the powers are averaged
before imposing the budgets. -/
def sums (a b P Q : ℝ) : Set ℝ :=
  {z | ∃ s ∈ laws a b 1, Feasible s P Q ∧ ∃ r : s.Ω → Rates,
    Integrable (fun w => (r w).sum) s.μ ∧ (∀ᵐ w ∂s.μ, (s.x w).Allows (r w)) ∧
    (∫ w, (r w).sum ∂s.μ) = z}

def best (a b P Q : ℝ) := sSup (closure (sums a b P Q))

theorem zero_mem (a b : ℝ) (hp : 0 ≤ P) (hq : 0 ≤ Q) : 0 ∈ sums a b P Q := by
  let r : Rates := ⟨0, 0, 0, 0⟩
  let x := silent 1
  refine ⟨_, single_mem a b x x Nat.one_pos le_rfl, (single_feasible ..).mpr ?_,
    fun _ => r, integrable_const _, ae_of_all _ (fun _ => ?_), ?_⟩
  · rw [show x.power = 0 from silent_power 1]
    exact ⟨hp, hq⟩
  · change (rows a b x x).Allows r
    constructor
    · exact ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩
    all_goals simp [rows, x, r, silent_row]
  · rw [integral_const, probReal_univ, one_smul]
    simp [r, Rates.sum]

theorem sum_bound (ha : a ^ 2 = g) (hb : b ^ 2 = g)
    (hg : 1 / 4 ≤ g) (hg1 : g < 1) (hp : 0 ≤ P) {z : ℝ} (hz : z ∈ sums a b P P) :
    z ≤ U g P P - penalty g / 4 := by
  obtain ⟨s, hs, hf, r, hi, hr, rfl⟩ := hz
  let p := (B₁ g P P)⁻¹ + g / B₂ g P P
  let q := g / B₁ g P P + (B₂ g P P)⁻¹
  obtain ⟨hu, hv⟩ := slopes_pos (show 0 < g by linarith) hp hp
  have hi₀ : Integrable (fun _ => 4 * U g P P) s.μ := integrable_const _
  have hi₁ := (s.int_p.sub' (integrable_const P)).const_mul p
  have hi₂ := (s.int_q.sub' (integrable_const P)).const_mul q
  have h := integral_mono_ae (hi.const_mul 4)
    (((hi₀.fun_add hi₁).fun_add hi₂).sub' (integrable_const (penalty g))) (by
      filter_upwards [hs, hr] with w hw hw'
      obtain ⟨m, hm, hm', x, y, he, hx, hy⟩ := hw
      have hdim : m = 1 := by omega
      subst m
      have ht := le_min hw'.sum_le_S hw'.sum_le_T
      rw [he] at ht
      rw [hx, hy]
      have hbound := state_bound ha hb hg hg1 hp x y
      rw [affine_form] at hbound
      exact (show 4 * (r w).sum ≤ 2 * min (rows a b x y).S (rows a b x y).T by
        linarith only [ht]).trans hbound)
  rw [integral_sub ((hi₀.fun_add hi₁).fun_add hi₂) (integrable_const _),
    integral_add (hi₀.fun_add hi₁) hi₂, integral_add hi₀ hi₁,
    integral_const_mul 4, integral_const_mul p, integral_const_mul q,
    integral_sub s.int_p (integrable_const P), integral_sub s.int_q (integrable_const P)] at h
  simp only [integral_const, probReal_univ, one_smul] at h
  have h₁ := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ p from hu.le) (sub_nonpos.mpr hf.1)
  have h₂ := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ q from hv.le) (sub_nonpos.mpr hf.2)
  linarith only [h, h₁, h₂]

theorem best_bound (ha : a ^ 2 = g) (hb : b ^ 2 = g)
    (hg : 1 / 4 ≤ g) (hg1 : g < 1) (hp : 0 ≤ P) :
    best a b P P ≤ U g P P - penalty g / 4 := by
  have hn : (sums a b P P).Nonempty := ⟨_, zero_mem a b hp hp⟩
  refine csSup_le hn.closure ?_
  exact closure_minimal (show sums a b P P ⊆ Set.Iic (U g P P - penalty g / 4)
    from fun _ hz => sum_bound ha hb hg hg1 hp hz) isClosed_Iic

/-- Even length-one letters beat separate decoding by a fixed constant
when the equal power budgets are sufficiently large. -/
theorem equal_power (ha : a ^ 2 = g) (hb : b ^ 2 = g) (hg : 1 / 4 ≤ g)
    (hg1 : g < 1) (hp : 0 < P) (hlarge : 8 * lossConstant g / penalty g ≤ P) :
    best a b P P + penalty g / 8 ≤ value (laws a b) 1 P P ∧
      best a b P P + penalty g / 8 ≤ Operational.sumCapacity a b P P := by
  have hg0 : 0 < g := by linarith
  have hδ := penalty_pos hg0 hg1
  have hsmall : lossConstant g / (1 + P) ≤ penalty g / 8 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [(div_le_iff₀ hδ).mp hlarge, hδ]
  have hr := (reference_loss ha hb hg0 hg1 Nat.one_pos hp.le hp.le le_rfl).trans hsmall
  have h : best a b P P + penalty g / 8 ≤ value (laws a b) 1 P P := by
    linarith only [hr, best_bound ha hb hg hg1 hp.le]
  exact ⟨h, h.trans (Operational.value_le_capacity a b hp hp 1)⟩

theorem separate_loss (ha : a ^ 2 = g) (hb : b ^ 2 = g) (hg : 1 / 4 ≤ g) (hg1 : g < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ P : ℝ in atTop,
      best a b P P + c ≤ Operational.sumCapacity a b P P := by
  refine ⟨penalty g / 8, div_pos (penalty_pos (by linarith) hg1) (by norm_num), ?_⟩
  filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop (8 * lossConstant g / penalty g)]
    with p hp hlarge
  exact (equal_power ha hb hg hg1 hp hlarge).2

end Separate
end Letters.Sharp

