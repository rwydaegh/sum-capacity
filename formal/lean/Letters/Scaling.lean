import Letters.Detection
import Letters.Separation

/-! The choices of M, b, s and w in the marked phase. All limits
are along the integer block lengths n with fixed k. -/
noncomputable section

namespace Letters.Scaling
open Real Filter Comparison Separation Detection
open scoped Topology

def x (k n : ℕ) := log (Q k n)
def r (k n : ℕ) := 2 * x k n / n
def s (k n : ℕ) := amplitude (β k) (x k n) n
def w (g : ℝ) (k n : ℕ) := g * Q k n / (s k n)^2

variable {k : ℕ} {g : ℝ}

theorem pq (hk : 3 ≤ k) (n : ℕ) : P k n = n * Q k n := by
  unfold P Q
  nth_rw 1 [show k = k - 1 + 1 by omega]
  rw [pow_succ, mul_comm]

theorem beta_bounds (hk : 3 ≤ k) : 1/2 ≤ β k ∧ β k ≤ 1 := by
  have hh : (3:ℝ) ≤ k := by exact_mod_cast hk
  have hp : (0:ℝ) < k-1 := by linarith
  have hl : 1 / ((k:ℝ)-1) ≤ 1/2 := (div_le_div_iff₀ hp (by norm_num)).mpr (by linarith)
  unfold β
  constructor
  · linarith
  · exact sub_le_self _ (by positivity)

theorem log_ratio (hk : 3 ≤ k) {n : ℕ} (hn : 0 < n) :
    log (Q k n / n) = β k * x k n := by
  have hh : (3:ℝ) ≤ k := by exact_mod_cast hk
  have hp : (0:ℝ) < k-1 := by linarith
  have hq : 0 < Q k n := by unfold Q; positivity
  rw [log_div hq.ne' (by positivity)]
  unfold x Q β
  rw [log_pow, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
  field_simp

theorem q_top (hk : 3 ≤ k) : Tendsto (Q k) atTop atTop :=
  (tendsto_pow_atTop (by omega : k - 1 ≠ 0)).comp (tendsto_natCast_atTop_atTop (R := ℝ))

theorem x_top (hk : 3 ≤ k) : Tendsto (x k) atTop atTop := tendsto_log_atTop.comp (q_top hk)

theorem nr_top (hk : 3 ≤ k) : Tendsto (fun n : ℕ => (n:ℝ) * r k n) atTop atTop := by
  refine ((x_top hk).const_mul_atTop (by norm_num : (0:ℝ) < 2)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  unfold r
  field_simp

theorem large (hk : 3 ≤ k) : ∀ᶠ n : ℕ in atTop, Large (β k) (x k n) n := by
  have hn := tendsto_natCast_atTop_atTop (R := ℝ)
  have hd : Tendsto (fun n : ℕ => x k n ^ 4 / (n:ℝ)) atTop (𝓝 0) := by
    have hh := (Real.isLittleO_pow_log_id_atTop (n := 4)).tendsto_div_nhds_zero.comp hn
    simpa [x, Q, Real.log_pow, mul_pow, Function.comp_def, mul_div_assoc] using
      hh.const_mul (((k-1 : ℕ):ℝ)^4)
  have hr : Tendsto (fun n => (3 * log (x k n))^2 / (x k n)) atTop (𝓝 0) := by
    have hh := (Real.isLittleO_pow_log_id_atTop (n := 2)).tendsto_div_nhds_zero.comp (x_top hk)
    simpa [mul_pow, Function.comp_def, mul_div_assoc] using hh.const_mul ((3:ℝ)^2)
  filter_upwards [(x_top hk).eventually (eventually_ge_atTop 400),
    (tendsto_log_atTop.comp (x_top hk)).eventually (eventually_ge_atTop 9),
    hd.eventually (gt_mem_nhds zero_lt_one), hr.eventually (gt_mem_nhds zero_lt_one),
    eventually_gt_atTop 0] with n hx hl he hf hn'
  refine ⟨(beta_bounds hk).1,(beta_bounds hk).2,hx,hl,?_,?_⟩
  · have hh := (div_lt_one (show 0 < x k n by linarith)).mp hf
    exact le_sqrt_of_sq_le hh.le
  · exact ((div_lt_one (show (0:ℝ) < n by positivity)).mp he).le

theorem ratio_limit (hk : 3 ≤ k) :
    Tendsto (fun n => s k n ^ 2 / r k n) atTop (𝓝 (β k)) := by
  have hb : 0 ≤ 2*β k := by linarith [(beta_bounds hk).1]
  have hx := x_top hk
  have ht := (tendsto_const_nhds (x := (1:ℝ))).div_atTop (tendsto_sqrt_atTop.comp hx)
  have ho : Tendsto (fun n => √(log (x k n)) / √(x k n)) atTop (𝓝 0) := by
    have hh := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hx).sqrt
    rw [sqrt_zero] at hh
    refine hh.congr' ?_
    filter_upwards [hx.eventually (eventually_gt_atTop 0)] with n hn
    exact Real.sqrt_div' _ hn.le
  have hu : Tendsto (fun n => √(2 * β k) + 1 / √(x k n) + 4 * (√(log (x k n)) / √(x k n)))
      atTop (𝓝 (√(2 * β k))) := by
    simpa only [add_zero, mul_zero, Function.comp_apply] using
      ((tendsto_const_nhds (x := √(2 * β k))).add ht).add (ho.const_mul 4)
  have hlim := (hu.pow 2).div_const 2
  rw [sq_sqrt hb, mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 0, hx.eventually (eventually_gt_atTop 0)] with n hn hp
  have hnp : (0:ℝ) < n := by positivity
  rw [s, r, amplitude, threshold, sqrt_mul hb, div_pow, sq_sqrt hnp.le]
  have hc : √(2 * β k) + 1 / √(x k n) + 4 * (√(log (x k n)) / √(x k n)) =
      (√(2 * β k)*√(x k n) + 1 + 4*√(log (x k n))) / √(x k n) := by
    field_simp
  rw [hc, div_pow, sq_sqrt hp.le]
  field_simp

theorem private_fraction (hk : 3 ≤ k) (g : ℝ) :
    Tendsto (fun n => w g k n / P k n) atTop (𝓝 0) := by
  have hβ : 0 < β k := by linarith [(beta_bounds hk).1]
  have ht := (ratio_limit hk).pos_mul_atTop hβ (nr_top hk)
  refine ((tendsto_const_nhds (x := g)).div_atTop ht).congr' ?_
  filter_upwards [eventually_gt_atTop 0, large hk] with n hn h
  have hs : 0 < s k n := (signal h).1
  have hq : 0 < Q k n := by unfold Q; positivity
  have hx : 0 < x k n := by linarith [h.size]
  have hr : 0 < r k n := by unfold r; positivity
  rw [pq hk, w]
  field_simp

theorem private_noise (hk : 3 ≤ k) (hg : 0 < g) :
    ∀ᶠ n in atTop, 0 < w g k n ∧ w g k n < P k n ∧
      1 / w g k n ≤ s k n ^ 2 ∧ 1 / w g k n ≤ 1 := by
  filter_upwards [large hk, eventually_gt_atTop 0,
    ((q_top hk).const_mul_atTop hg).eventually (eventually_ge_atTop 1),
    (private_fraction hk g).eventually (gt_mem_nhds zero_lt_one)] with n h hn hq hu
  have hs : 0 < s k n := (signal h).1
  have hp : 0 < P k n := by unfold P; positivity
  have hw : 1 / w g k n ≤ s k n ^ 2 := by
    rw [w, one_div_div]
    exact div_le_self (sq_nonneg _) hq
  refine ⟨div_pos (zero_lt_one.trans_le hq) (by positivity), (div_lt_one hp).mp hu, hw, hw.trans ?_⟩
  have hx : 1 ≤ x k n ^ 2 := by nlinarith [h.size]
  have hh : 2 * s k n ^ 2 ≤ 1 := (small_variance h).trans (div_le_self zero_le_one hx)
  linarith

end Letters.Scaling
