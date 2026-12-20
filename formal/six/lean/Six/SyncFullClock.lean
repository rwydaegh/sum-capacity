import Six.Basic
import Six.SyncClock

/-! The two paths on the full half-line, including all endpoint values. -/

noncomputable section

namespace Six.Sync

open Set Real Filter
open scoped Topology

structure FullClock (A : ℝ) where
  finite : ∀ B, Clock A B
  T : ℝ
  cost : ℝ
  T_pos : 0 < T
  same_k : ∀ B, (finite B).k = (finite A).k
  same_s : ∀ B, (finite B).s = (finite A).s
  same_h : ∀ B, (finite B).h = (finite A).h
  same_rate : ∀ B, (finite B).rate = (finite A).rate
  same_charge : ∀ B, (finite B).charge = (finite A).charge
  same_acc : ∀ B, (finite B).acc = (finite A).acc
  k_end : Tendsto (finite A).k atTop (𝓝 T)
  s_end : Tendsto (finite A).s atTop atTop
  charge_end : Tendsto (finite A).charge atTop (𝓝 cost)
  acc_end : ∀ w, log (3/2) ≤ w → (finite A).acc w = 0

section FiniteReference

variable {P T t a b : ℝ}

/-- The finite-reference comparison starts at log b and ends at direct heat T. -/
def lowFullClock (hP : 0 < P) (hT : 0 < T) (ha : 0 < a) (hb : 0 < b) :
    FullClock (log b) where
  finite := fun B => lowClock (log b) B hP hT ha hb (exp_log hb).symm.le
  T := T
  cost := 1/(P+T)
  T_pos := hT
  same_k := fun _ => rfl
  same_s := fun _ => rfl
  same_h := fun _ => rfl
  same_rate := fun _ => rfl
  same_charge := fun _ => rfl
  same_acc := fun _ => rfl
  k_end := (k_endpoint hP hT ha hb).comp tendsto_exp_atTop
  s_end := (s_atTop hP hT ha hb).comp tendsto_exp_atTop
  charge_end := tendsto_const_nhds.div
    (((k_endpoint hP hT ha hb).comp tendsto_exp_atTop).const_add P) (by positivity)
  acc_end := fun _ _ => rfl

theorem lowFullClock_s_start (hP : 0 < P) (hT : 0 < T) (ha : 0 < a) (hb : 0 < b)
    (B : ℝ) : ((lowFullClock hP hT ha hb).finite B).s (log b) = a := by
  change s P T a b (exp (log b)) = a
  rw [exp_log hb, s_start hP hT ha hb]

theorem lowFullClock_k_start (hP : 0 < P) (ht : 0 < t) (htT : t < T) (hb : 0 < b)
    (B : ℝ) :
    ((lowFullClock hP (ht.trans htT) (div_pos ht (p_pos hP ht htT)) hb).finite B).k (log b) = t := by
  change P * h P T (s P T (t / p P T t) b (exp (log b))) = t
  rw [exp_log hb, k_initial_path hP ht htT hb]

theorem lowFullClock_charge_start (hP : 0 < P) (ht : 0 < t) (htT : t < T) (hb : 0 < b)
    (B : ℝ) :
    ((lowFullClock hP (ht.trans htT) (div_pos ht (p_pos hP ht htT)) hb).finite B).charge (log b) =
      1/(P+t) := by
  change 1/(P + P * h P T (s P T (t / p P T t) b (exp (log b)))) = 1/(P+t)
  rw [exp_log hb, k_initial_path hP ht htT hb]

end FiniteReference

section InfiniteReference

variable {d q : ℝ}

/-- The infinite-reference comparison with integrated acceleration lam. -/
def highFullClock (hd : 0 < d) (hdq : d ≤ q) (lam : ℝ) : FullClock (log (d/q)) where
  finite := fun B => highClock _ B d (d/q) (fun z => lam * bump z) (continuous_const.mul bump_cont)
  T := (q+d) * exp (-q/(q+d)+lam)
  cost := 0
  T_pos := mul_pos (add_pos (hd.trans_le hdq) hd) (exp_pos _)
  same_k := fun _ => rfl
  same_s := fun _ => rfl
  same_h := fun _ => rfl
  same_rate := fun _ => rfl
  same_charge := fun _ => rfl
  same_acc := fun _ => rfl
  k_end := accelerated_terminal hd hdq lam
  s_end := tendsto_exp_atTop
  charge_end := tendsto_const_nhds
  acc_end := by
    intro w hw
    change lam * bump w = 0
    have hz : bump w = 0 := by
      by_contra hn
      exact (not_lt.mpr hw) (bump_support (subset_tsupport bump hn)).2
    rw [hz, mul_zero]

theorem highFullClock_k_start (hd : 0 < d) (hdq : d ≤ q) (lam B : ℝ) :
    ((highFullClock hd hdq lam).finite B).k (log (d/q)) = d :=
  highNoise_start hd (div_pos hd (hd.trans_le hdq)) (fun z => lam * bump z)

theorem highFullClock_s_start (hd : 0 < d) (hdq : d ≤ q) (lam B : ℝ) :
    ((highFullClock hd hdq lam).finite B).s (log (d/q)) = d/q :=
  exp_log (div_pos hd (hd.trans_le hdq))

end InfiniteReference

section TerminalLimit

variable {ι : Type*} {l : Filter ι} {d q : ι → ℝ}

theorem terminal_tendsto (hd : Tendsto d l (𝓝 0)) (hq : Tendsto q l (𝓝 (exp 1)))
    (lam : ℝ) :
    Tendsto (fun i => (q i+d i) * exp (-q i/(q i+d i)+lam)) l (𝓝 (exp lam)) := by
  have he := hq.add hd
  rw [add_zero] at he
  have hf := he.mul (((hq.neg.div he (exp_pos 1).ne').add_const lam).rexp)
  rw [neg_div, div_self (exp_pos 1).ne', ← exp_add, add_neg_cancel_left] at hf
  exact hf

theorem terminal_margin (hd : Tendsto d l (𝓝 0)) (hq : Tendsto q l (𝓝 (exp 1)))
    {lam : ℝ} (hlam : 0 < lam) :
    ∀ᶠ i in l, 1 + (exp lam - 1)/2 < (q i+d i) * exp (-q i/(q i+d i)+lam) := by
  have he := one_lt_exp_iff.mpr hlam
  exact (terminal_tendsto hd hq lam).eventually (lt_mem_nhds (by linarith))

end TerminalLimit

end Six.Sync
