import Six.SyncJoinSlow
import Six.SyncJoinAxes

/-! The two estimation errors use the very same three clocks as the
entropy identity. The high clock is defined even for an empty block. -/

noncomputable section
namespace Six.SyncJoin.Setup
open MeasureTheory ProbabilityTheory Letters Letters.Channel Real Sync SyncGradient
  SyncSeparation Finset Set

variable {n m : ℕ} (s : Setup n m) (lam : ℝ)

def run (i : Fin (n+m)) : Clock (log (s.d/s.q)) (log (19/5)+1) :=
  (full s.hd s.hdq lam s.L i).finite _

def oppositeHeat (w : ℝ) (i : Fin (n+m)) := (s.run lam i).s w

def directHeat (w : ℝ) (i : Fin (n+m)) := (s.run lam i).k w

def rates (w : ℝ) (i : Fin (n+m)) :=
  (s.run lam i).rate w * (1+(s.run lam i).s w)^2

def early := log (s.d/s.q) < log (3/10)

theorem inside (h : s.early) : J ⊆ Ioo (log (s.d/s.q)) (log (19/5)+1) :=
  fun _ hw => ⟨lt_of_lt_of_le h hw.1, lt_of_le_of_lt hw.2 (lt_add_one _)⟩

theorem heat_deriv (h : s.early) (w : ℝ) (hw : w ∈ J) (i) :
    HasDerivAt (fun v => s.oppositeHeat lam v i) (s.rates lam w i*s.oppositeHeat lam w i) w :=
  s_deriv_clock (s.run lam i) (s.inside h hw)

theorem heat_pos (h : s.early) (w : ℝ) (hw : w ∈ J) (i) : 0 < s.oppositeHeat lam w i :=
  (s.run lam i).s_pos w (Ioo_subset_Icc_self (s.inside h hw))

theorem rates_cont (h : s.early) (i) : ContinuousOn (fun w => s.rates lam w i) J :=
  ((s.run lam i).rate_cont.mul
    ((continuousOn_const.add (s.run lam i).s_cont).pow 2)).mono
      ((s.inside h).trans Ioo_subset_Icc_self)

theorem high_zero (i : Fin m) : s.oppositeHeat lam 0 (Fin.natAdd n i) = 1 := by
  rw [oppositeHeat, run, full, L, cat_right]
  exact exp_zero

theorem acc_nn (hl : 0 ≤ lam) (i : Fin (n+m)) (w : ℝ) : 0 ≤ (s.run lam i).acc w := by
  unfold run full
  cases s.L i with
  | low => exact le_rfl
  | high => exact mul_nonneg hl (bump_nonneg _)

variable (X Z : Word (n+m))

def quick := fast (axes (n+m)) Z.p Z.X (s.oppositeHeat lam) (highs n m)

def risk := slow X (s.directHeat lam) (highs n m)
  (highNoise s.d (s.d/s.q) (fun w => lam*bump w))

def variance := ∑ i,
  ∫ w in J, η (axes (n+m)) Z.p Z.X (s.oppositeHeat lam w) i

theorem variance_bound (I : Finset (Fin (n+m))) :
    (∑ i ∈ I, ∫ w in J, η (axes (n+m)) Z.p Z.X (s.oppositeHeat lam w) i) ≤ s.variance lam Z :=
  sum_le_sum_of_subset_of_nonneg (subset_univ _)
    (fun _ _ _ => integral_nonneg fun _ => η_nonneg _ _ _ _ _)

theorem variance_nn : 0 ≤ s.variance lam Z :=
  sum_nonneg fun _ _ => integral_nonneg fun _ => η_nonneg _ _ _ _ _

theorem quick_nn (w : ℝ) : 0 ≤ s.quick lam Z w :=
  fast_nonneg _ _ _ _ _ _

theorem risk_nn (w : ℝ) (hw : w ∈ J) : 0 ≤ s.risk lam X w :=
  slow_nn _ _ _ _ (fun _ _ => exp_pos _) w hw

theorem risk_decay (h : s.early) (hl : 0 ≤ lam) (hb : ∀ w ∈ J, lam*bump w ≤ 1/10) :
    ∀ x ∈ J, ∀ y ∈ J, x < y →
      exp (-(7/10)*(y-x)) * s.risk lam X x ≤ s.risk lam X y :=
  slow_clock X (highs n m) (s.run lam) (s.inside h)
    (fun i w _ => s.acc_nn lam hl i w) hb s.d (s.d/s.q)

theorem quick_cont (h : s.early) : ContinuousOn (s.quick lam Z) J := by
  refine continuousOn_finsetSum (f := fun i w => e_sq (axes (n+m)) Z.p Z.X
    (s.oppositeHeat lam w) i) (highs n m) fun i _ => ?_
  exact fun w hw => (gradient (axes (n+m)) Z.p Z.X i (s.heat_deriv lam h w hw)
    (s.heat_pos lam h w hw)).continuousAt.continuousWithinAt

theorem gap_int (h : s.early) (hl : 0 ≤ lam) (hb : ∀ w ∈ J, lam*bump w ≤ 1/10) :
    IntegrableOn (gap (s.risk lam X) (s.quick lam Z)) J :=
  gap_integrable (fun w _ => s.quick_nn lam Z w) (s.risk_nn lam X)
    ((s.quick_cont lam Z h).integrableOn_compact isCompact_Icc)
    (slow_integrable (s.risk_decay lam X h hl hb))

end Six.SyncJoin.Setup
