import Six.SyncJoinLocal
import Six.SyncJoinPosterior

/-! Explicit constants for the localized derivative argument. -/

noncomputable section
namespace Six.SyncJoin.Setup
open MeasureTheory ProbabilityTheory Letters Letters.Channel Real Sync SyncGradient
  SyncComplement SyncSeparation Set
open scoped RealInnerProductSpace

/-- Chosen before the accuracy parameter or the length of the
projection window. -/
structure Caps (b : Base) (c : Band) where
  G : ℝ
  R : ℝ
  hG : 0 ≤ G
  hR : 1 ≤ R
  capV : (7000:ℝ)^2 + 2*7000 ≤ b.B
  capR : jointFactor R ≤ b.J
  fastRate : c.fastRate ≤ R
  lowRate : c.lowRate ≤ R
  price : 47600000 ≤ R
  high : G ≤ R
  slope : G*47600000 ≤ R
  low : G*2*c.lowRate ≤ R
  bump : ∀ w ∈ central, Sync.bump w ≤ G

variable {n m : ℕ} (s : Setup n m) {b : Base} {r : Margin b}
  {ε : ℝ} (a : Accuracy r ε) (X Z : Word (n+m)) (p : s.Part X Z r.lam) {c : Band}

structure Probe where
  Q : ℝ → Field X Z
  P : ℝ → Field X Z
  support : ∀ w ∈ J, ∀ i ∈ highs n m, Q w i = 0
  square : IntegrableOn (fun w => ‖s.combined r.lam X Z w-Q w‖^2) J
  probe_int : IntegrableOn (fun w => ‖P w‖^2) J
  proj_int : IntegrableOn (fun w => ‖Q w‖^2) J
  proj : ∀ w ∈ J, ‖Q w‖^2 ≤ 100*p.q w
  test : ∀ w ∈ J, ⟪s.innovation r.lam X Z w,Q w⟫ = ⟪P w,Q w⟫
  probe : (∫ w in J, ‖P w‖^2) ≤ a.δ*(SyncLabel.power s.L Z + highLoss n m Z)

variable {s a X Z p}

def local_of_posterior (cap : Caps b c) (h : s.Range r.lam c) (z : s.Probe a X Z p)
    (hs : ∀ i, AxisBound r (s.L i))
    (hσ : 4*b.F*p.σ^2 ≤ 1) (hspeed : ∀ w ∈ wide, s.Speeds r.lam w p.σ)
    (hp : ∀ w ∈ wide, Nonempty (s.Posterior r.lam X Z p w (z.Q w))) :
    s.Local a hs X Z p c := by
  refine ⟨26000000,21600,2,cap.G,7000,cap.R,z.Q,z.P,by norm_num,by norm_num,by norm_num,
    cap.hG,by norm_num,cap.hR,cap.capV,cap.capR,cap.fastRate,cap.lowRate,?_,by norm_num,
    cap.high,?_,cap.low,hσ,cap.bump,z.support,z.square,z.probe_int,z.proj_int,?_,z.test,
    z.probe,?_,?_⟩
  · norm_num
    exact cap.price
  · norm_num
    exact cap.slope
  · intro w hw
    exact (z.proj w hw).trans (mul_le_mul_of_nonneg_right (by norm_num)
      (p.nn w (Part.span_wide h.early (J_wide hw))))
  · intro w hw
    obtain ⟨t⟩ := hp w hw
    exact (pointwise h.early h.acceleration hw (hspeed w hw) _ t).1
  · intro w hw
    have hu := J_wide (central_subset hw)
    obtain ⟨t⟩ := hp w hu
    exact (pointwise h.early h.acceleration hu (hspeed w hu) _ t).2

end Six.SyncJoin.Setup
