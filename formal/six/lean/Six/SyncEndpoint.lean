import Six.SyncIntegral

/-! The two kinds of coordinates in the integrated entropy identity.
A finite reference P has initial and terminal heats t and T. All high
coordinates use the same initial variance d and nominal signal power q. -/

noncomputable section
namespace Six.Sync

open Letters Letters.Channel Letters.Entropy Real Set MeasureTheory Finset

inductive Axis where
  | low (P t T : ℝ) (hP : 0 < P) (ht : 0 < t) (htT : t < T)
  | high

namespace Axis

variable {d q : ℝ} (hd : 0 < d) (hdq : d ≤ q) (lam : ℝ)

def clock : Axis → FullClock (log (d/q))
  | low _ _ _ hp ht htT => lowFullClock hp (ht.trans htT)
      (div_pos ht (p_pos hp ht htT)) (div_pos hd (hd.trans_le hdq))
  | high => highFullClock hd hdq lam

/-- U,V denote the two input energies before dividing by the square
roots of k,s. On a low axis the actual displacement energy is pV. -/
def start (q d U V : ℝ) : Axis → ℝ
  | low P t T _ _ _ => log t - log (P+t) - (U + p P T t * V - P)/(P+t)
  | high => log d - log (q+d) - q/(q+d) * (V-1)

/-- The last reading is already in unit-noise coordinates. -/
def finish (U : ℝ) : Axis → ℝ
  | low P _ T _ _ _ => log T - log (P+T) - (U-P)/(P+T)
  | high => 0

def displacement (V : ℝ) : Axis → ℝ
  | low P t T _ _ _ => (1/(p P T t+t) - 1/(P+t)) * (p P T t * V)
  | high => 0

theorem k_start (i : Axis) :
    ((clock hd hdq lam i).finite (log (d/q))).k (log (d/q)) =
      match i with
      | low _ t _ _ _ _ => t
      | high => d := by
  cases i with
  | low _ _ _ hp ht htT =>
    exact lowFullClock_k_start hp ht htT (div_pos hd (hd.trans_le hdq)) _
  | high => exact highFullClock_k_start hd hdq lam _

theorem s_start (i : Axis) :
    ((clock hd hdq lam i).finite (log (d/q))).s (log (d/q)) =
      match i with
      | low P t T _ _ _ => t/p P T t
      | high => d/q := by
  cases i with
  | low _ _ _ hp ht htT =>
    exact lowFullClock_s_start hp (ht.trans htT) (div_pos ht (p_pos hp ht htT))
      (div_pos hd (hd.trans_le hdq)) _
  | high => exact highFullClock_s_start hd hdq lam _

private theorem frac {p t : ℝ} (hp : 0 < p) (ht : 0 < t) (V : ℝ) :
    V / (1+t/p) = p * V / (p+t) := by
  rw [show 1+t/p = (p+t)/p by field_simp]
  field_simp

theorem balance (i : Axis) (U V : ℝ) :
    start q d U V i +
      correction ((clock hd hdq lam i).finite (log (d/q))) U V (log (d/q)) -
      (clock hd hdq lam i).cost * U = finish U i + displacement V i := by
  rw [correction, s_start]
  cases i with
  | low P t T hp ht htT =>
    have hT := ht.trans htT
    have hu := lowFullClock_charge_start hp ht htT (div_pos hd (hd.trans_le hdq)) (log (d/q))
    have hc := log_ratio_add_f_p hp ht htT
    rw [log_div ht.ne' hT.ne', log_div (by positivity) (by positivity)] at hc
    simp only [clock, hu, start, finish, displacement, one_div_div]
    change _ + (_ + V / (1 + t / p P T t) + _) - 1/(P+T) * U = _
    rw [frac (p_pos hp ht htT) ht, show f (p P T t / t) = _ from
      eq_sub_of_add_eq' hc]
    ring
  | high =>
    have hq := hd.trans_le hdq
    change log d - log (q+d) - q/(q+d) * (V-1) +
      (0 * U + V / (1+d/q) + f (1/(d/q))) - 0 * U = 0 + 0
    rw [frac hq hd, one_div_div, eq_sub_of_add_eq' (log_add_f_div hq hd)]
    ring

end Axis

variable {n : ℕ} {d q : ℝ} (hd : 0 < d) (hdq : d ≤ q) (lam : ℝ)
  (L : Fin n → Axis) (X Z : Word n)

def full (k : Fin n) : FullClock (log (d/q)) := Axis.clock hd hdq lam (L k)

def startingEntropy : ℝ :=
  jointEntropy (clocks (full hd hdq lam L)) X Z (log (d/q)) +
  ∑ k, Axis.start q d (energy X.p X.X k) (energy Z.p Z.X k) (L k)

def endingEntropy : ℝ :=
  terminalEntropy (full hd hdq lam L) X +
  ∑ k, Axis.finish (energy X.p X.X k) (L k)

def shiftPrice : ℝ := ∑ k, Axis.displacement (energy Z.p Z.X k) (L k)

def axisBump (w : ℝ) : Axis → ℝ
  | Axis.low _ _ _ _ _ _ => 0
  | Axis.high => bump w

def signedTerm (w : ℝ) : ℝ :=
  let c := clocks (full hd hdq lam L)
  perturb X.p Z.p (direct c X w) (opposite c Z w) (fun k => axisBump w (L k))

private theorem axis_acceleration (w : ℝ) (i : Axis) :
    ((Axis.clock hd hdq lam i).finite (log (d/q))).acc w = lam * axisBump w i := by
  cases i with
  | high => rfl
  | low => exact (mul_zero _).symm

open Letters.InformationDerivative Letters.ShiftLaw
open scoped RealInnerProductSpace

theorem acceleration_eq :
    acceleration (clocks (full hd hdq lam L)) X Z =
      fun w => lam * signedTerm hd hdq lam L X Z w := by
  funext w
  let c := clocks (full hd hdq lam L)
  let x := direct c X w
  have he (i : X.I) :
      (WithLp.toLp 2 (fun k => (c k).acc w * x i k) : Space n) =
      lam • (WithLp.toLp 2 (fun k => axisBump w (L k) * x i k) : Space n) := by
    ext k
    change (c k).acc w * x i k = lam * (axisBump w (L k) * x i k)
    rw [← mul_assoc, ← axis_acceleration hd hdq]
    rfl
  change perturb X.p Z.p x (opposite c Z w) (fun k => (c k).acc w) =
    lam * perturb X.p Z.p x (opposite c Z w) (fun k => axisBump w (L k))
  simp only [perturb, he, real_inner_smul_right, mul_left_comm _ lam,
    ← Finset.mul_sum, integral_const_mul]

theorem signedTerm_integrable :
    IntegrableOn (signedTerm hd hdq lam L X Z) (Ioi (log (d/q))) := by
  let A := log (d/q)
  let B := max A (log (3/2))
  let C := full hd hdq lam L
  let c := fun k => (C k).finite B
  have hh : A ≤ B := le_max_left _ _
  have hx : ContinuousOn (signedTerm hd hdq lam L X Z) (Icc A B) := by
    let D := fun w (ij : X.I × Z.I) =>
      WithLp.toLp 2 (fun k => axisBump w (L k) * direct c X w ij.1 k)
    have hD : ContinuousOn D (Icc A B) := by
      refine continuousOn_pi.mpr fun ij =>
        (PiLp.continuous_toLp 2 (fun _ : Fin n => ℝ)).comp_continuousOn ?_
      refine continuousOn_pi.mpr fun k => ContinuousOn.mul ?_
        ((PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) k).comp_continuousOn
          (continuousOn_pi.mp (direct_cont c X) ij.1))
      cases L k with
      | high => exact bump_cont.continuousOn
      | low => exact continuousOn_const
    have hu := velocity_cont (mix X.p Z.p) (reading_cont c X Z) hD
    simp only [reading, D, direct, opposite, c, FullClock.same_k, FullClock.same_s] at hu
    exact hu
  rw [← Ioc_union_Ioi_eq_Ioi hh, integrableOn_union]
  refine ⟨(hx.intervalIntegrable_of_Icc (μ := volume) hh).1, ?_⟩
  have he : EqOn (signedTerm hd hdq lam L X Z) (fun _ => 0) (Ioi B) := by
    intro w hw
    have hz : bump w = 0 := by
      by_contra hn
      exact (not_lt.mpr ((le_max_right A _).trans (mem_Ioi.mp hw).le))
        (bump_support (subset_tsupport bump hn)).2
    have hzero (i : Axis) : axisBump w i = 0 := by cases i <;> simp [axisBump, hz]
    have hv : (WithLp.toLp 2 (fun _ : Fin n => (0 : ℝ)) : Space n) = 0 := rfl
    simp [signedTerm, perturb, hzero, hv]
  exact (integrableOn_congr_fun he measurableSet_Ioi).mpr (integrable_zero _ _ _)

/-- The three-block entropy identity in the manuscript. The correction
on a low coordinate has coefficient 1/(p+t) - 1/(P+t) on the actual
displacement power pV. All high coordinates have zero shift price. -/
theorem endpoint_identity :
    startingEntropy hd hdq lam L X Z =
    endingEntropy hd hdq lam L X + shiftPrice L Z -
    (∫ t in Ioi (log (d/q)), remainder (clocks (full hd hdq lam L)) X Z t) +
    lam * ∫ t in Ioi (log (d/q)), signedTerm hd hdq lam L X Z t := by
  have he := sum_congr (s₁ := (univ : Finset (Fin n))) rfl fun k _ =>
    Axis.balance hd hdq lam (L k) (energy X.p X.X k) (energy Z.p Z.X k)
  simp only [sum_add_distrib, sum_sub_distrib] at he
  unfold startingEntropy endingEntropy shiftPrice
  rw [flow_infinite, acceleration_eq, integral_const_mul]
  unfold budget terminalBudget clocks full
  linarith only [he]

end Six.Sync
