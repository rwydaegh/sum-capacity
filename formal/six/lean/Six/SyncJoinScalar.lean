import Six.SyncJoinUniform
import Six.SyncJoinExperiment
import Six.SyncJoinPoint

/-! A pointwise projected test suffices. The projection is averaged
over the probe noise in the posterior calculation, while its original
squared norm remains available in the innovation bound. -/

noncomputable section
namespace Six.SyncJoin.Setup
open MeasureTheory ProbabilityTheory Letters Letters.Channel Real Sync SyncGradient
  SyncComplement SyncSeparation Set Filter
open scoped RealInnerProductSpace

variable {n m : ℕ} (s : Setup n m) {b : Base} {r : Margin b}
  {ε : ℝ} (a : Accuracy r ε) (hs : ∀ i, AxisBound r (s.L i))
  (X Z : Word (n+m)) (p : s.Part X Z r.lam) {c : Band}

def ScalarControl : Prop := ∀ w ∈ wide, ∃ d : Field X Z,
    Nonempty (s.Posterior r.lam X Z p w d) ∧ (∀ i ∈ highs n m, d i = 0) ∧
      (w ∈ J → ⟪s.innovation r.lam X Z w,d⟫ ≤
        √(a.δ*(SyncLabel.power s.L Z + highLoss n m Z)/6*(100*p.q w)))

local notation "F" => p.pay 26000000 21600

variable {s a hs X Z p}

theorem scalar_estimates (h : s.Range r.lam c)
    (rates : ∀ w ∈ wide, s.Speeds r.lam w p.σ) (z : s.ScalarControl a X Z p) :
    (∀ w ∈ wide, 0 ≤ F w) ∧
    (∀ w ∈ J, gap (s.risk r.lam X) (s.quick r.lam Z) w ≤ F w) ∧
    (∀ w ∈ central, |s.turn X Z r.lam w - s.risk r.lam X w| ≤ F w + 2*SyncLabel.power s.L Z) ∧
    ∀ w ∈ J, ‖s.innovation r.lam X Z w‖^2 ≤
      F w + 2*√(a.δ*(SyncLabel.power s.L Z + highLoss n m Z)/6*(100*p.q w)) := by
  have he (w) (hw : w ∈ wide) (d : Field X Z) (t : s.Posterior r.lam X Z p w d) :=
    pointwise h.early h.acceleration hw (rates w hw) d t
  refine ⟨?_,?_,?_,?_⟩
  · intro w hw
    obtain ⟨d,⟨t⟩,_⟩ := z w hw
    exact (sq_nonneg _).trans (he w hw d t).1
  · intro w hw
    obtain ⟨d,⟨t⟩,hd,_⟩ := z w (J_wide hw)
    exact (s.mismatch r.lam X Z h.early w hw d hd).trans (he w (J_wide hw) d t).1
  · intro w hw
    have hu := J_wide (central_subset hw)
    obtain ⟨d,⟨t⟩,_⟩ := z w hu
    exact (he w hu d t).2
  · intro w hw
    obtain ⟨d,⟨t⟩,_,hd⟩ := z w (J_wide hw)
    exact innovation_point (s.innovation_pair r.lam X Z w) (he w (J_wide hw) d t).1 (hd hw)

theorem scalar_separate (hs : ∀ i, AxisBound r (s.L i)) (h : s.Range r.lam c)
    (cap : Caps b c) (hg : Geometry (n := n) (m := m) (principal n m Z) c)
    (hσ : 4*b.F*p.σ^2 ≤ 1) (rates : ∀ w ∈ wide, s.Speeds r.lam w p.σ)
    (z : s.ScalarControl a X Z p) {P H : ℝ} (u : s.Gain a hs X Z p P H) :
    Nonempty (s.Separate a hs X Z (p.portion hs) c P H) := by
  let d₁ := s.stats hs X Z (p.portion hs)
  obtain ⟨hn,hgap,ht,hi⟩ := scalar_estimates h rates z
  have hpay := p.pay_bound hs h.early (by norm_num : (0:ℝ) ≤ 26000000)
    (by norm_num : (0:ℝ) ≤ 21600) hn
  norm_num at hpay
  have hh := p.pay_int h.early 26000000 21600
  have hj : J ⊆ s.span := J_wide.trans (Part.span_wide h.early)
  have he : (d₁).E ≤ c.lowRate*((d₁).U+(d₁).η) := by
    have hu := low_bound h hg
    rw [principal,rotated_power,rotated_cov] at hu
    exact hu
  refine ⟨⟨cap.R,7000,∫ w in u.I,u.g w,cap.hR,by norm_num,cap.capV,cap.capR,cap.fastRate,
    cap.lowRate,hσ,?_,?_,?_,?_,u.window⟩⟩
  · rw [principal,quick_rotate]
    refine (setIntegral_mono_on (s.gap_int r.lam X Z h.early r.hlam.le h.acceleration)
      hh measurableSet_Icc hgap).trans (hpay.trans ?_)
    exact mul_le_mul cap.price ((le_add_of_nonneg_right (d₁).hU).trans
      (le_add_of_nonneg_right (d₁).hη)) (d₁).M_nn (zero_le_one.trans cap.hR)
  · rw [add_assoc (d₁).M]
    exact s.signed_cost hs X Z h.early h.acceleration cap.hG (by norm_num : (0:ℝ) ≤ 2)
      (d₁).hE (d₁).M_nn (add_nonneg (d₁).hU (d₁).hη) cap.bump hh
      (fun w hw => hn w (J_wide hw)) ht hpay he cap.high cap.slope cap.low
  · have hq := setIntegral_mono_set p.int (ae_restrict_of_forall_mem measurableSet_Ioi p.nn)
      (Eventually.of_forall hj)
    have hη : (d₁).η = ∫ w in J, ‖s.innovation r.lam X Z w‖^2 :=
      (s.variance_rotate (rotation n m Z) r.lam Z h.early).trans
        (s.innovation_total r.lam X Z h.early).2.symm
    rw [hη]
    exact variance_total (s.innovation_total r.lam X Z h.early).1 hh (p.int.mono_set hj)
      (fun w hw => p.nn w (hj hw)) (integral_nonneg fun _ => sq_nonneg _)
      (mul_nonneg a.hδ.le (add_nonneg (d₁).hE (d₁).hW)) (d₁).M_nn hi
      (hpay.trans (mul_le_mul_of_nonneg_right (by norm_num) (d₁).M_nn)) hq
  · exact projected_density a u.Y u.D u.interval measurableSet_Ioi u.contained
      p.int p.nn u.int u.measurable (add_nonneg (d₁).hE (d₁).hW) u.split u.score u.probe u.reference

end Six.SyncJoin.Setup
