import Six.SyncJoinLimits
import Six.SyncFast

/-! The slow rate for the high input from its own observation.
Each posterior variance is monotone along the full diagonal heat path.
The last clock supplies the exponential rate even in dimension zero. -/

noncomputable section
namespace Six.SyncJoin
open MeasureTheory ProbabilityTheory Letters Letters.Channel Letters.Entropy
  Letters.InformationDerivative MMSE Real Finset SyncSeparation Set
open scoped RealInnerProductSpace

variable {n : ℕ} (X : Word n) (i : Fin n) (T : ℝ → Fin n → ℝ)

theorem M_nonneg (w : ℝ) : 0 ≤ M (axes n) X.p X.X (T w) i := by
  apply integral_nonneg
  intro y
  refine mul_nonneg (pdf_pos _ _ _).le ?_
  rw [cov_centered]
  refine sum_nonneg fun a _ => ?_
  rw [mul_assoc, ← sq]
  exact mul_nonneg (post_nonneg _ _ _ _) (sq_nonneg _)

theorem M_mono {d : ℝ → Fin n → ℝ}
    (ht : ∀ w ∈ J, ∀ j, 0 < T w j) (hn : ∀ w ∈ J, ∀ j, 0 ≤ d w j)
    (hd : ∀ w ∈ J, ∀ j, HasDerivAt (fun v => T v j) (d w j) w) :
    MonotoneOn (fun w => M (axes n) X.p X.X (T w) i) J := by
  have he (w) (hw : w ∈ J) := M_derivative (axes n) X.p X.X i (hd w hw) (ht w hw)
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
  · exact fun w hw => (he w hw).continuousAt.continuousWithinAt
  · exact fun w hw => (he w (interior_subset hw)).differentiableAt.differentiableWithinAt
  intro w hw
  rw [(he w (interior_subset hw)).deriv]
  exact sum_nonneg fun j _ => mul_nonneg (div_nonneg (hn w (interior_subset hw) j) (sq_nonneg _))
    (integral_nonneg fun y => mul_nonneg (pdf_pos _ _ _).le (sq_nonneg _))

variable (U : Finset (Fin n)) (k : ℝ → ℝ)

def slow (w : ℝ) := (∑ i ∈ U, M (axes n) X.p X.X (T w) i) / k w

theorem slow_nn (hk : ∀ w ∈ J, 0 < k w) (w : ℝ) (hw : w ∈ J) :
    0 ≤ slow X T U k w :=
  div_nonneg (sum_nonneg fun i _ => M_nonneg X i T w) (hk w hw).le

theorem slow_rate {d : ℝ → Fin n → ℝ} {a : ℝ → ℝ}
    (ht : ∀ w ∈ J, ∀ j, 0 < T w j) (hn : ∀ w ∈ J, ∀ j, 0 ≤ d w j)
    (hd : ∀ w ∈ J, ∀ j, HasDerivAt (fun v => T v j) (d w j) w)
    (hk : ∀ w ∈ J, 0 < k w) (hlog : ∀ w ∈ J, HasDerivAt (fun v => log (k v)) (a w) w)
    (ha : ∀ w ∈ J, a w ≤ 7/10) :
    ∀ x ∈ J, ∀ y ∈ J, x < y →
      exp (-(7/10)*(y-x)) * slow X T U k x ≤ slow X T U k y := by
  apply slow_of_clock (slow_nn X T U k hk) hk hlog ha
  intro x hx y hy hxy
  change k x * slow X T U k x ≤ k y * slow X T U k y
  rw [slow, slow, mul_div_cancel₀ _ (hk x hx).ne', mul_div_cancel₀ _ (hk y hy).ne']
  exact sum_le_sum fun i _ => M_mono X i T ht hn hd hx hy hxy

section Clock
open Sync

variable {A B : ℝ} (C : Fin n → Clock A B) {lam : ℝ}

def speed (c : Clock A B) (w : ℝ) := c.rate w * (1+c.h w)^2 + c.acc w

theorem k_deriv (c : Clock A B) {w : ℝ} (hw : w ∈ Ioo A B) :
    HasDerivAt c.k (speed c w * c.k w) w := by
  have he := (c.log_k_deriv w hw).exp
  rw [exp_log (c.k_pos w (Ioo_subset_Icc_self hw)), mul_comm] at he
  refine he.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hw.1 hw.2] with z hz
  exact (exp_log (c.k_pos z (Ioo_subset_Icc_self hz))).symm

theorem high_speed (hsmall : ∀ w ∈ J, lam*bump w ≤ 1/10) (w : ℝ) (hw : w ∈ J) :
    1/(1+exp w)^2 + lam*bump w ≤ 7/10 := by
  have he : 3/10 ≤ exp w := (log_le_iff_le_exp (by norm_num)).mp hw.1
  have h : 1/(1+exp w)^2 ≤ 6/10 := by
    refine (div_le_iff₀ (by positivity)).mpr ?_
    nlinarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1+3/10)
      (show 1+3/10 ≤ 1+exp w by linarith only [he]) 2]
  linarith only [h, hsmall w hw]

theorem slow_clock (hw : J ⊆ Ioo A B) (ha : ∀ i w, w ∈ J → 0 ≤ (C i).acc w)
    (hsmall : ∀ w ∈ J, lam*bump w ≤ 1/10) (d b : ℝ) :
    let k := highNoise d b (fun w => lam*bump w)
    let T := fun w i => (C i).k w
    ∀ x ∈ J, ∀ y ∈ J, x < y →
      exp (-(7/10)*(y-x)) * slow X T U k x ≤ slow X T U k y := by
  intro k T
  have ht (w) (h : w ∈ J) (i) := (C i).k_pos w (Ioo_subset_Icc_self (hw h))
  have hd (w) (h : w ∈ J) (i) := k_deriv (C i) (hw h)
  exact slow_rate X T U k ht (fun w h i => mul_nonneg (add_nonneg
    (mul_nonneg ((C i).rate_nonneg _ (Ioo_subset_Icc_self (hw h))) (sq_nonneg _))
    (ha i w h)) (ht w h i).le) hd
    (fun _ _ => exp_pos _) (fun w _ => highNoise_log_deriv d b (continuous_const.mul bump_cont) w)
    (high_speed hsmall)

end Clock
end Six.SyncJoin
