import Letters.LongLetter

/-! A concrete choice of all eight bounds in the marked phase. We use
the smaller bound for b₂ obtained by ignoring the first common message.
The three sums S, T and D do not use b₂. -/
noncomputable section

namespace Letters.MarkedRows
open Real MeasureTheory Filter Comparison Sharp Scaling Detection
  Separation Price MarkedPhase LongLetter IndexRate
open scoped Topology

/-- Twice the private rate per coordinate.
The two finite entropy terms differ by the information that the noisy
private observation reveals about the marks. -/
def infoShift (g : ℝ) (k n : ℕ) (v : ListSpace k n) :=
  let e := fun i => Projection.direction (axis n) (v i)
  let c := fun ρ a => 2 * MarkPrediction.loss (x k n) (threshold (β k) (x k n)) e ρ a / n
  c (Delta.corr (w g k n) 1) (Delta.spread (w g k n) 1) - c 0 1

def privateRate (g : ℝ) (k n : ℕ) :=
  log (1 + w g k n) + ∫ v, infoShift g k n v ∂lists k n

def row (g : ℝ) (k n : ℕ) : Rows :=
  let p := P k n
  let q := Q k n
  let a := privateRate g k n
  let d := difference g k n - a
  let h := log (1 + g*p)
  let y := log (B₂ g p q) - e₂ g k n
  ⟨a, log (1+p), a + IndexRate.rate g k n, log (B₁ g p q) - e₁ g k n,
    0, y - h, h + d, y + d⟩

variable {g : ℝ} {k n : ℕ}

theorem shift_bound (hk : 3 ≤ k) (hg : 0 < g) :
    ∀ᶠ n in atTop, ∀ v : ListSpace k n, |infoShift g k n v| ≤ 12 / x k n := by
  filter_upwards [large hk,private_noise hk hg,eventually_gt_atTop 0] with n hl hw hn
  intro v
  let e := fun i => Projection.direction (axis n) (v i)
  let b := threshold (β k) (x k n)
  have he (i) : ‖e i‖ = 1 := Projection.norm_direction (axis_unit hn) _
  have hx : 0 < x k n := by linarith [hl.size]
  have hb : 1 ≤ b := le_add_of_nonneg_left (sqrt_nonneg _)
  have hb' : b ≤ 2*x k n := (threshold_bounds hl).2.1
  have hb'' : b+1 ≤ 3*x k n := by linarith [hl.size]
  have hr : (Fintype.card (Index k n) : ℝ) / n = exp (β k * x k n) := by
    rw [← log_ratio hk hn,exp_log (by unfold Q; positivity)]
    simp [Index,Q]
  let c := fun ρ a => 2 * MarkPrediction.loss (x k n) b e ρ a / n
  have hc {ρ a : ℝ} (hρ : 0 ≤ ρ) (hs : ρ^2 + a^2 = 1) :
      0 ≤ c ρ a ∧ c ρ a ≤ 12 / x k n := by
    have hu : ρ ≤ 1 := by nlinarith [sq_nonneg a]
    obtain ⟨h₁,h₂⟩ := MarkPrediction.bound e he hb hb' hu hs
    refine ⟨by unfold c; positivity,?_⟩
    have hm : exp (β k * x k n) * exp (-(b^2)/2) ≤ 1 / x k n ^ 3 := mark_cost hl
    have hh := sub_nonneg.mpr hu
    calc
      c ρ a ≤ 2 * (Fintype.card (Index k n) * (2*x k n *
          ((1-ρ)*((b+1)*exp (-(b^2)/2))))) / n := by unfold c; gcongr
      _ = 4*x k n * (1-ρ) * (b+1) * (exp (β k * x k n)*exp (-(b^2)/2)) := by
        rw [← hr]
        ring
      _ ≤ 4*x k n * 1 * (3*x k n) * (1 / x k n ^ 3) := by
        have hle : 1-ρ ≤ 1 := by linarith
        gcongr
      _ = _ := by field_simp; ring
  have hf := hc (a := 1) (ρ := 0) le_rfl (by norm_num)
  have ht := hc (ρ := Delta.corr (w g k n) 1) (sqrt_nonneg _) (Delta.coefficients hw.1 one_pos).1
  change |c (Delta.corr (w g k n) 1) (Delta.spread (w g k n) 1) - c 0 1| ≤ _
  rw [abs_le]
  constructor <;> linarith [hf.1,hf.2,ht.1,ht.2]

theorem integrable_shift (hk : 3 ≤ k) (hg : 0 < g) :
    ∀ᶠ n in atTop, Integrable (infoShift g k n) (lists k n) := by
  filter_upwards [shift_bound hk hg] with n hn
  have hm : Measurable (infoShift g k n) :=
    ((measurable_const.mul (measurable_loss k n _ _)).div_const _).sub
      ((measurable_const.mul (measurable_loss k n 0 1)).div_const _)
  apply (integrable_const (12 / x k n)).mono' hm.aestronglyMeasurable
  filter_upwards with v
  rw [Real.norm_eq_abs]
  exact hn v

theorem private_error (hk : 3 ≤ k) (hg : 0 < g) :
    Tendsto (fun n => privateRate g k n - log (1+w g k n)) atTop (𝓝 0) := by
  have hu := (tendsto_const_nhds (x := (12:ℝ))).div_atTop (x_top hk)
  refine squeeze_zero_norm' ?_ hu
  filter_upwards [shift_bound hk hg] with n hn
  rw [privateRate, add_sub_cancel_left]
  simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using norm_integral_le_of_norm_le_const
    (μ := lists k n) (f := infoShift g k n) (C := 12 / x k n)
    (Filter.Eventually.of_forall fun v => by rw [Real.norm_eq_abs]; exact hn v)

theorem marked
    (hs : 0 ≤ privateRate g k n) (hi : 0 ≤ IndexRate.rate g k n)
    (ha : privateRate g k n + IndexRate.rate g k n ≤ log (B₁ g (P k n) (Q k n)) - e₁ g k n)
    (hb : privateRate g k n ≤ log (1 + g * P k n) + difference g k n)
    (hc : log (1 + g * P k n) ≤ log (B₂ g (P k n) (Q k n)) - e₂ g k n)
    (hd : log (B₁ g (P k n) (Q k n)) - log (1 + P k n) ≤ IndexRate.rate g k n) :
    Marked g k n (row g k n) := by
  have hn : 0 ≤ e₁ g k n := ListLoss.cost_nonneg _ _ _
  refine ⟨?_,?_,?_,?_⟩
  · constructor <;> simp only [row] <;> linarith
  · simp [Rows.S,row]
  · simp only [Rows.T,row]; ring
  · simp only [Rows.D,row]; ring

theorem power_top (hg : 0 < g) (hk : 3 ≤ k) : Tendsto (w g k) atTop atTop := by
  refine tendsto_atTop_mono' _ ?_ ((q_top hk).const_mul_atTop hg)
  filter_upwards [large hk,eventually_gt_atTop 0] with n hl hn
  have hs : 0 < s k n := (signal hl).1
  have hu : 2 * s k n ^ 2 ≤ 1 :=
    (small_variance hl).trans (div_le_self zero_le_one (by nlinarith [hl.size]))
  have hq : 0 < Q k n := by unfold Q; positivity
  rw [w,le_div_iff₀ (by positivity)]
  exact mul_le_of_le_one_right (by positivity) (by linarith)

theorem power_margin (hg : 0 < g) (hk : 3 ≤ k) :
    ∀ᶠ n in atTop, log (1+w g k n) + 5 ≤ log (1+g*P k n) := by
  have hh : Tendsto (fun n => (1+w g k n)/P k n) atTop (𝓝 0) := by
    simpa only [add_div,zero_add] using
      ((tendsto_const_nhds (x := (1:ℝ))).div_atTop (PhaseLimits.p_top hk)).add
        (private_fraction hk g)
  filter_upwards [hh.eventually (gt_mem_nhds (show (0:ℝ) < g / exp 5 by positivity)),
    eventually_gt_atTop 0, (power_top hg hk).eventually (eventually_gt_atTop 0)]
    with n he hn hw
  have hp : 0 < P k n := by unfold P; positivity
  have hu := (div_lt_div_iff₀ hp (exp_pos _)).mp he
  rw [← log_exp 5, ← log_mul (by positivity) (by positivity)]
  exact log_le_log (by positivity) (by linarith)

theorem rate_zero (hg : 0 < g) (hk : 3 ≤ k) :
    Tendsto (IndexRate.rate g k) atTop (𝓝 0) := by
  have hr : Tendsto (r k) atTop (𝓝 0) := by
    have hh := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    unfold r
    simpa [x,Q,log_pow,Function.comp_def,mul_div_assoc,mul_assoc] using
      hh.const_mul (2 * ((k-1 : ℕ):ℝ))
  have hi := (IndexRate.limit hk hg).mul hr
  rw [mul_zero] at hi
  refine hi.congr' ?_
  filter_upwards [eventually_gt_atTop 0,(x_top hk).eventually (eventually_gt_atTop 0)] with n hn hx
  exact div_mul_cancel₀ _ (show r k n ≠ 0 by unfold r; positivity)

theorem error_small (hk : 3 ≤ k) {u : ℕ → ℝ}
    (hu : Tendsto (fun n => Q k n * u n / r k n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (n:ℝ)*u n) atTop (𝓝 0) := by
  have ht : Tendsto (fun n => 2 * x k n / Q k n) atTop (𝓝 0) := by
    simpa [x,Function.comp_def,mul_div_assoc] using
      (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp (q_top hk)).const_mul 2
  have hh := hu.mul ht
  rw [zero_mul] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop 0,(x_top hk).eventually (eventually_gt_atTop 0)] with n hn hx
  have hq : 0 < Q k n := by unfold Q; positivity
  unfold r
  field_simp

theorem common_one (hg : 0 < g) (hk : 3 ≤ k) :
    ∀ᶠ n in atTop, log (B₁ g (P k n) (Q k n)) - log (1 + P k n) ≤ IndexRate.rate g k n := by
  have hh := (nr_top hk).atTop_mul_pos zero_lt_one (IndexRate.limit hk hg)
  have he := PhaseLimits.excess hk g one_pos
  filter_upwards [eventually_gt_atTop 0,(x_top hk).eventually (eventually_gt_atTop 0),
    he.eventually (gt_mem_nhds (show g / 1 < g+1 by linarith)),
    hh.eventually (eventually_ge_atTop (g+1))] with n hn hx hlu hhi
  have hp : 0 < P k n := by unfold P; positivity
  have hq : 0 < Q k n := by unfold Q; positivity
  have hr : 0 < r k n := by unfold r; positivity
  have hid : log (B₁ g (P k n) (Q k n)) - log (1+P k n) =
      log (1 + g * Q k n / (1 + P k n)) := by
    rw [← log_div (by unfold B₁; positivity) (by positivity)]
    congr 1
    unfold B₁
    field_simp
  rw [hid]
  rw [one_mul] at hlu
  rw [mul_assoc, mul_div_cancel₀ _ hr.ne'] at hhi
  exact (mul_le_mul_iff_right₀ (by positivity : (0:ℝ) < n)).mp (hlu.le.trans hhi)

theorem common_two (hg : 0 < g) (hk : 3 ≤ k) :
    ∀ᶠ n in atTop, log (1+g*P k n) ≤ log (B₂ g (P k n) (Q k n)) - e₂ g k n := by
  have hu := error_small hk (ListLoss.small_second hk hg)
  have hv := PhaseLimits.excess hk 1 hg
  have hp : 0 < 1/g := by positivity
  filter_upwards [eventually_gt_atTop 0, hu.eventually (gt_mem_nhds (half_pos hp)),
    hv.eventually (lt_mem_nhds (half_lt_self hp))] with n hn hl hh
  have hp' : 0 < P k n := by unfold P; positivity
  have hq : 0 < Q k n := by unfold Q; positivity
  have hid : log (1 + 1 * Q k n / (1+g*P k n)) =
      log (B₂ g (P k n) (Q k n)) - log (1+g*P k n) := by
    rw [← log_div (by unfold B₂; positivity) (by positivity)]
    congr 1
    unfold B₂
    field_simp
  have he := (mul_le_mul_iff_right₀ (by positivity : (0:ℝ) < n)).mp (hl.le.trans hh.le)
  rw [hid] at he
  exact le_sub_comm.mp he

theorem difference_limit (hg : 0 < g) (hg1 : g < 1) (hk : 3 ≤ k) :
    Tendsto (difference g k) atTop (𝓝 (L g)) := by
  have hu := ((tendsto_const_nhds (x := (4:ℝ))).div_atTop (x_top hk)).const_add 1
  have hh := (hu.const_mul (A g)).div_atTop (power_top hg hk)
  have hz : Tendsto (fun n => ∫ v, gap g k n v ∂lists k n) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh ?_ ?_
    · filter_upwards [LongLetter.pointwise hk hg hg1] with n h
      exact integral_nonneg fun v => (h v).1
    · filter_upwards [LongLetter.pointwise hk hg hg1,integrable_gap hk hg hg1] with n h hi
      exact (integral_mono hi (integrable_const _) (fun v => (h v).2)).trans_eq (by simp)
  unfold difference
  simpa only [sub_zero] using hz.const_sub (L g)

theorem valid (hg : 0 < g) (hg1 : g < 1) (hk : 3 ≤ k) :
    ∀ᶠ n in atTop, Marked g k n (row g k n) := by
  have hl := private_error hk hg
  have hw := power_top hg hk
  have he : Tendsto (e₁ g k) atTop (𝓝 0) := by
    refine ((error_small hk (ListLoss.small_first hk hg)).div_atTop
      (tendsto_natCast_atTop_atTop (R := ℝ))).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact mul_div_cancel_left₀ _ (by positivity : (n:ℝ) ≠ 0)
  filter_upwards [power_margin hg hk,common_one hg hk, common_two hg hk,
    hl.eventually (lt_mem_nhds (by norm_num : (-1:ℝ) < 0)),
    hl.eventually (gt_mem_nhds zero_lt_one),he.eventually (gt_mem_nhds zero_lt_one),
    (rate_zero hg hk).eventually (gt_mem_nhds zero_lt_one),
    (difference_limit hg hg1 hk).eventually (lt_mem_nhds (L_pos hg hg1)),
    hw.eventually (eventually_gt_atTop (exp 1)),eventually_gt_atTop 0] with
    n hm hd hc hmin hmax herr hrate hdelta ht hn
  have hp : 0 < P k n := by unfold P; positivity
  have hq : 0 < Q k n := by unfold Q; positivity
  have h₁ : 1 ≤ log (1+w g k n) := by
    simpa using log_le_log (exp_pos 1) (show exp 1 ≤ 1+w g k n by linarith)
  have h₂ : log (1+g*P k n) ≤ log (1+P k n) :=
    log_le_log (by positivity) (by linarith [mul_le_of_le_one_left hp.le hg1.le])
  have h₃ : log (1+P k n) ≤ log (B₁ g (P k n) (Q k n)) :=
    log_le_log (by positivity) (by unfold B₁; linarith [mul_pos hg hq])
  exact marked (by linarith) (by linarith) (by linarith)
    (by linarith) hc hd

/-- All three phase rows and the common split are now specified. -/
theorem achievable_rows (hg : 0 < g) (hg1 : g < 1) (hk : 3 ≤ k) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∃ t : Rates, (data g k (row g k) n).rows.Allows t ∧
      P k n * (Separation.U g k n - t.sum) ≤ A g / 4 + α g * m₀ g * (1 + L g * β k) + ε :=
  LongLetter.split hk hg hg1 (valid hg hg1 hk) ε hε

end Letters.MarkedRows
