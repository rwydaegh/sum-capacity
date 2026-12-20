import Six.SyncDerivative
import Six.Operational
import Six.SyncClock
import Six.SyncSquare

/-! The finite-interval entropy identity for synchronized independent
finite inputs. Coordinates with the same clock form one block.
The two units of measurement in each coordinate are k and s. -/

noncomputable section
namespace Six.Sync

open Letters Letters.Channel Letters.Entropy Letters.InformationDerivative
open Letters.ShiftLaw Real Set MeasureTheory Finset
open scoped Topology Interval

variable {n : ℕ} {A B w : ℝ} (C : Fin n → Clock A B) (X Z : Word n)

/-- Multiplication by this factor puts variance u in unit noise coordinates. -/
def invStd (u : ℝ) : ℝ := exp (-log u / 2)

theorem invStd_sq {u : ℝ} (hu : 0 < u) : invStd u ^ 2 = u⁻¹ := by
  rw [invStd, ← exp_nat_mul]
  push_cast
  rw [show 2 * (-log u / 2) = -log u by ring, exp_neg, exp_log hu]

theorem invStd_eq {u : ℝ} (hu : 0 < u) : invStd u = (√u)⁻¹ := by
  apply (sq_eq_sq₀ (show 0 ≤ invStd u from (exp_pos _).le) (by positivity)).mp
  rw [invStd_sq hu, inv_pow, sq_sqrt hu.le]

private theorem invStd_deriv {k : ℝ → ℝ} {a : ℝ}
    (hd : HasDerivAt (fun z => log (k z)) a w) (x : ℝ) :
    HasDerivAt (fun z => invStd (k z) * x) (-a * (invStd (k w) * x) / 2) w := by
  refine (((hd.neg.div_const 2).exp).mul_const x).congr_deriv ?_
  simp only [invStd, Pi.neg_apply]
  ring

private theorem from_log {k : ℝ → ℝ} {a : ℝ} (hk : ∀ t ∈ Icc A B, 0 < k t)
    (hw : w ∈ Ioo A B) (hd : HasDerivAt (fun z => log (k z)) a w) :
    HasDerivAt k (k w * a) w := by
  have he := hd.exp
  rw [exp_log (hk w (Ioo_subset_Icc_self hw))] at he
  refine he.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hw.1 hw.2] with z hz
  exact (exp_log (hk z (Ioo_subset_Icc_self hz))).symm

def normalized (X : Word n) (u : Fin n → ℝ) (i : X.I) : Space n :=
  WithLp.toLp 2 fun k => invStd (u k) * X.X i k

theorem normalized_centered (u : Fin n → ℝ) (k : Fin n) :
    ∑ i, X.p.prob i * normalized X u i k = 0 := by
  have hp := congrArg (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => ℝ) k) X.centered
  rw [map_sum, map_zero] at hp
  simp only [map_smul, smul_eq_mul] at hp
  change ∑ i, X.p.prob i * (invStd (u k) * X.X i k) = 0
  rw [show (∑ i, X.p.prob i * (invStd (u k) * X.X i k)) =
    invStd (u k) * ∑ i, X.p.prob i * X.X i k by
      simp only [mul_sum, mul_left_comm (X.p.prob _) (invStd _)] ]
  exact mul_eq_zero_of_right _ hp

theorem energy_normalized (u : Fin n → ℝ) (k : Fin n) (hu : 0 < u k) :
    energy X.p (normalized X u) k = energy X.p X.X k / u k := by
  change (∑ i, X.p.prob i * (invStd (u k) * X.X i k)^2) =
    (∑ i, X.p.prob i * (X.X i k)^2) / u k
  simp only [mul_pow, invStd_sq hu, div_eq_mul_inv, sum_mul]
  exact sum_congr rfl fun _ _ => by ring

def direct (w : ℝ) := normalized X (fun k => (C k).k w)
def opposite (w : ℝ) := normalized Z (fun k => (C k).s w)

def reading (w : ℝ) := sumCenters (direct C X w) (opposite C Z w)

def velocity (w : ℝ) (ij : X.I × Z.I) : Space n := WithLp.toLp 2 fun k =>
  -(((C k).rate w * (1+(C k).h w)^2 + (C k).acc w) * direct C X w ij.1 k +
    (C k).rate w * (1+(C k).s w)^2 * opposite C Z w ij.2 k) / 2

private theorem continuous_normalized {u : Fin n → ℝ → ℝ}
    (hu : ∀ k, ContinuousOn (u k) (Icc A B))
    (hpos : ∀ k w, w ∈ Icc A B → 0 < u k w) :
    ContinuousOn (fun w => normalized X (fun k => u k w)) (Icc A B) := by
  apply continuousOn_pi.mpr
  intro i
  refine (PiLp.continuous_toLp 2 (fun _ : Fin n => ℝ)).comp_continuousOn ?_
  exact continuousOn_pi.mpr fun k =>
    ((((hu k).log (fun y hy => (hpos k y hy).ne')).neg.div_const 2).rexp.mul continuousOn_const)

theorem direct_cont : ContinuousOn (direct C X) (Icc A B) :=
  continuous_normalized X (u := fun k => (C k).k) (fun k => (C k).k_cont)
    (fun k => (C k).k_pos)

theorem opposite_cont : ContinuousOn (opposite C Z) (Icc A B) :=
  continuous_normalized Z (u := fun k => (C k).s) (fun k => (C k).s_cont)
    (fun k => (C k).s_pos)

theorem reading_cont : ContinuousOn (reading C X Z) (Icc A B) :=
  continuousOn_pi.mpr fun ij =>
    (continuousOn_pi.mp (direct_cont C X) ij.1).add
      (continuousOn_pi.mp (opposite_cont C Z) ij.2)

theorem reading_deriv (hw : w ∈ Ioo A B) :
    HasDerivAt (reading C X Z) (velocity C X Z w) w := by
  apply hasDerivAt_pi.mpr
  intro ij
  let L := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm.toContinuousLinearMap
  have h : HasDerivAt (fun t k => reading C X Z t ij k) (fun k => velocity C X Z w ij k) w := by
    apply hasDerivAt_pi.mpr
    intro k
    have hu := invStd_deriv ((C k).log_k_deriv w hw) (X.X ij.1 k)
    have hv := invStd_deriv ((C k).log_s_deriv w hw) (Z.X ij.2 k)
    refine (hu.add hv).congr_deriv ?_
    change _ = -(((_ + _) * (invStd _ * _) + _ * (invStd _ * _))) / 2
    ring
  exact L.hasFDerivAt.comp_hasDerivAt w h

/-- In a finite-reference block the first term is the first energy
divided by P+k. In the last block the clock has zero charge. -/
def correction (c : Clock A B) (U V w : ℝ) : ℝ :=
  c.charge w * U + V / (1 + c.s w) + f (1 / c.s w)

theorem correction_cont (c : Clock A B) (U V : ℝ) :
    ContinuousOn (correction c U V) (Icc A B) := by
  have hc : ContinuousOn (fun t => 1/c.s t) (Icc A B) :=
    continuousOn_const.div c.s_cont (fun t ht => (c.s_pos t ht).ne')
  refine ((c.charge_cont.mul continuousOn_const).add
    (continuousOn_const.div (continuousOn_const.add c.s_cont)
      (fun t ht => (add_pos one_pos (c.s_pos t ht)).ne'))).add ?_
  exact fun t ht => (f_cont (one_div_pos.mpr (c.s_pos t ht)).le).comp_continuousWithinAt (f := fun z => 1 / c.s z) (hc t ht)

theorem correction_deriv (c : Clock A B) (U V : ℝ) (hw : w ∈ Ioo A B) :
    HasDerivAt (correction c U V)
      (-(c.rate w * (1 + (c.h w)^2 * (U / c.k w) + (c.s w)^2 * (V / c.s w)))) w := by
  have hs := c.s_pos w (Ioo_subset_Icc_self hw)
  have hk := c.k_pos w (Ioo_subset_Icc_self hw)
  have hd := (from_log c.s_pos hw (c.log_s_deriv w hw)).const_add 1
  refine ((((c.charge_deriv w hw).mul_const U).add
    ((hasDerivAt_const w V).fun_div hd (add_pos one_pos hs).ne')).add
      (c.f_deriv w hw)).congr_deriv ?_
  field_simp
  ring

def budget (w : ℝ) : ℝ :=
  ∑ k, correction (C k) (energy X.p X.X k) (energy Z.p Z.X k) w

def powerRate (w : ℝ) : ℝ :=
  ∑ k, (C k).rate w *
    (1 + ((C k).h w)^2 * energy X.p (direct C X w) k +
      ((C k).s w)^2 * energy Z.p (opposite C Z w) k)

theorem budget_cont : ContinuousOn (budget C X Z) (Icc A B) :=
  continuousOn_finsetSum _ fun _ _ => correction_cont _ _ _

theorem budget_deriv (hw : w ∈ Ioo A B) :
    HasDerivAt (budget C X Z) (-powerRate C X Z w) w := by
  unfold budget powerRate
  rw [← sum_neg_distrib]
  refine HasDerivAt.fun_sum fun k _ => ?_
  unfold direct opposite
  rw [energy_normalized X _ k ((C k).k_pos w (Ioo_subset_Icc_self hw)),
    energy_normalized Z _ k ((C k).s_pos w (Ioo_subset_Icc_self hw))]
  exact correction_deriv _ _ _ hw

def remainder (w : ℝ) : ℝ :=
  loss X.p Z.p (direct C X w) (opposite C Z w) (fun k => (C k).h w)
    (fun k => (C k).s w) (fun k => (C k).rate w) ((exp w)^2 / (1+exp w)^2)

def acceleration (w : ℝ) : ℝ :=
  perturb X.p Z.p (direct C X w) (opposite C Z w) (fun k => (C k).acc w)

def entropyValue (w : ℝ) : ℝ :=
  2 * entropy (mix X.p Z.p) (reading C X Z w) - budget C X Z w

theorem remainder_nonneg (hw : w ∈ Icc A B) : 0 ≤ remainder C X Z w :=
  loss_nonneg _ _ _ _ _ _ _ _ (fun k => (C k).rate_nonneg w hw) (by positivity)

theorem entropyValue_cont : ContinuousOn (entropyValue C X Z) (Icc A B) :=
  (continuousOn_const.mul ((differentiable_entropy _).continuous.comp_continuousOn
    (reading_cont C X Z))).sub (budget_cont C X Z)

theorem acceleration_cont : ContinuousOn (acceleration C X Z) (Icc A B) := by
  let D := fun w (ij : X.I × Z.I) =>
    WithLp.toLp 2 (fun k => (C k).acc w * direct C X w ij.1 k)
  have hc : ContinuousOn D (Icc A B) := by
    refine continuousOn_pi.mpr fun ij =>
      (PiLp.continuous_toLp 2 (fun _ : Fin n => ℝ)).comp_continuousOn ?_
    exact continuousOn_pi.mpr fun k =>
      (C k).acc_cont.mul ((PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) k).comp_continuousOn
        (continuousOn_pi.mp (direct_cont C X) ij.1))
  exact velocity_cont (mix X.p Z.p) (reading_cont C X Z) hc

/-- Add a primitive of the signed part before using the fundamental
theorem. The remaining derivative is nonnegative, so integrability
follows without a separate uniform bound on the posterior squares. -/
theorem integrate_remainder {F R J : ℝ → ℝ} (hab : A ≤ B)
    (hc : ContinuousOn F (Icc A B)) (hj : ContinuousOn J (Icc A B))
    (hr : ∀ t ∈ Icc A B, 0 ≤ R t)
    (hd : ∀ t ∈ Ioo A B, HasDerivAt F (R t - J t) t) :
    IntervalIntegrable R volume A B ∧
    F A = F B - (∫ t in A..B, R t) + ∫ t in A..B, J t := by
  let G := fun t => F t + ∫ v in A..t, J v
  have hi : IntervalIntegrable J volume A B := hj.intervalIntegrable_of_Icc hab
  have hp := intervalIntegral.continuousOn_primitive_interval' hi left_mem_uIcc
  rw [uIcc_of_le hab] at hp
  have hg : ContinuousOn G (Icc A B) := hc.add hp
  have d (t : ℝ) (ht : t ∈ Ioo A B) : HasDerivAt G (R t) t := by
    have hu := hj.mono (show Icc A t ⊆ Icc A B from Icc_subset_Icc le_rfl ht.2.le)
    have hJ := intervalIntegral.integral_hasDerivAt_right (hu.intervalIntegrable_of_Icc ht.1.le)
      ((hj.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht)
      (hj.continuousAt (Icc_mem_nhds ht.1 ht.2))
    exact ((hd t ht).add hJ).congr_deriv (sub_add_cancel _ _)
  have hR : IntervalIntegrable R volume A B := by
    apply intervalIntegral.intervalIntegrable_deriv_of_nonneg (g := G)
    · rwa [uIcc_of_le hab]
    · rw [min_eq_left hab, max_eq_right hab]
      exact d
    · rw [min_eq_left hab, max_eq_right hab]
      exact fun _ ht => hr _ (Ioo_subset_Icc_self ht)
  refine ⟨hR, ?_⟩
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hg d hR]
  unfold G
  rw [intervalIntegral.integral_same]
  ring

theorem reading_entropy_deriv (hw : w ∈ Ioo A B) :
    HasDerivAt (fun t => 2 * entropy (mix X.p Z.p) (reading C X Z t))
      ((remainder C X Z w - acceleration C X Z w) - powerRate C X Z w) w :=
  entropy_step (x := direct C X w) (z := opposite C Z w)
    (h := fun k => (C k).h w) (s := fun k => (C k).s w)
    (r := fun k => (C k).rate w) (D := fun k => (C k).acc w)
    (C := (exp w)^2 / (1 + exp w)^2) (reading_deriv C X Z hw)
    (fun _ _ => rfl) (fun _ _ _ => rfl)
    (fun k => (C k).matching w (Ioo_subset_Icc_self hw))
    (normalized_centered X (fun k => (C k).k w))

/-- The derivative of the Gaussian cross entropy terms cancels every
coordinate's dimension and power terms. Only the loss and the signed
change of the last block remain. -/
theorem entropyValue_deriv (hw : w ∈ Ioo A B) :
    HasDerivAt (entropyValue C X Z) (remainder C X Z w - acceleration C X Z w) w := by
  refine ((reading_entropy_deriv C X Z hw).sub (budget_deriv C X Z hw)).congr_deriv ?_
  ring

/-- Both terms in the finite-interval entropy identity are integrable
on every closed interval of the synchronized path. -/
theorem remainder_integral (hab : A ≤ B) :
    IntervalIntegrable (remainder C X Z) volume A B ∧
    IntervalIntegrable (acceleration C X Z) volume A B ∧
    0 ≤ (∫ t in A..B, remainder C X Z t) ∧
    entropyValue C X Z A = entropyValue C X Z B -
      (∫ t in A..B, remainder C X Z t) + ∫ t in A..B, acceleration C X Z t := by
  obtain ⟨hi, he⟩ := integrate_remainder hab (entropyValue_cont C X Z)
    (acceleration_cont C X Z) (fun _ hw => remainder_nonneg C X Z hw)
    (fun _ hw => entropyValue_deriv C X Z hw)
  exact ⟨hi, (acceleration_cont C X Z).intervalIntegrable_of_Icc hab,
    intervalIntegral.integral_nonneg hab (fun _ hw => remainder_nonneg C X Z hw), he⟩

/-- Total entropy in doubled units, in noise-one coordinates. -/
def jointEntropy (w : ℝ) :=
  2 * entropy (mix X.p Z.p) (reading C X Z w) - n * (1 + log (2 * π))

/-- Integrated entropy identity. The first term in each endpoint
budget is absent on coordinates using the infinite-reference clock.
The integral of the loss retains both the squares and the posterior
cross term. This holds for arbitrary internal dependence of the
coordinates of either word. -/
theorem flow (hab : A ≤ B) :
    jointEntropy C X Z A = jointEntropy C X Z B +
      (budget C X Z A - budget C X Z B) -
      (∫ t in A..B, remainder C X Z t) + ∫ t in A..B, acceleration C X Z t := by
  have he := (remainder_integral C X Z hab).2.2.2
  unfold entropyValue at he
  unfold jointEntropy
  linarith only [he]

end Six.Sync
