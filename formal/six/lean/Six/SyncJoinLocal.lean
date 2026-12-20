import Six.SyncJoinDensity
import Six.SyncJoinAcceleration
import Six.SyncJoinFields
import Six.SyncJoinInvariance

/-! Local estimates before the gain calculation. The high mismatch
and innovation variance are obtained from the same common-noise
residual. Its square and the signed error are charged pointwise
against the derivative of the actual interaction information. -/

noncomputable section
namespace Six.SyncJoin.Setup
open MeasureTheory ProbabilityTheory Letters Letters.Channel Real Sync SyncGradient
  SyncComplement SyncSeparation Set Filter
open scoped RealInnerProductSpace

variable {n m : ℕ} (s : Setup n m) {b : Base} {r : Margin b}
  {ε : ℝ} (a : Accuracy r ε) (hs : ∀ i, AxisBound r (s.L i))
  (X Z : Word (n+m)) (p : s.Part X Z r.lam) (c : Band)
local notation "d₁" => s.stats hs X Z (p.portion hs)

/-- Q is the low projection averaged over the extra probe noise.
P is a test with the same pairing against Q as the innovation.
Only scalar square integrability is required on the test vectors. -/
structure Local where
  B : ℝ
  K : ℝ
  A : ℝ
  G : ℝ
  V : ℝ
  R : ℝ
  Q : ℝ → Field X Z
  P : ℝ → Field X Z
  hB : 0 ≤ B
  hK : 0 ≤ K
  hA : 0 ≤ A
  hG : 0 ≤ G
  hV : 0 ≤ V
  hR : 1 ≤ R
  capV : V^2 + 2*V ≤ b.B
  capR : jointFactor R ≤ b.J
  fastRate : c.fastRate ≤ R
  lowRate : c.lowRate ≤ R
  price : B + 1000*K ≤ R
  priceV : B + 1000*K ≤ V^2
  high : G ≤ R
  slope : G*(B+1000*K) ≤ R
  low : G*A*c.lowRate ≤ R
  speed : 4*b.F*p.σ^2 ≤ 1
  bump : ∀ w ∈ central, Sync.bump w ≤ G
  support : ∀ w ∈ J, ∀ i ∈ highs n m, Q w i = 0
  square : IntegrableOn (fun w => ‖s.combined r.lam X Z w-Q w‖^2) J
  probe_int : IntegrableOn (fun w => ‖P w‖^2) J
  proj_int : IntegrableOn (fun w => ‖Q w‖^2) J
  proj : ∀ w ∈ J, ‖Q w‖^2 ≤ V^2*p.q w
  test : ∀ w ∈ J, ⟪s.innovation r.lam X Z w,Q w⟫ = ⟪P w,Q w⟫
  probe : (∫ w in J, ‖P w‖^2) ≤ a.δ*((d₁).E+(d₁).W)
  error : ∀ w ∈ wide, ‖s.combined r.lam X Z w-Q w‖^2 ≤ p.pay B K w
  turn : ∀ w ∈ central, |s.turn X Z r.lam w - s.risk r.lam X w| ≤ p.pay B K w + A*(d₁).E

namespace Local
variable {s a hs X Z p c} (l : s.Local a hs X Z p c)
  (h : s.Range r.lam c)

theorem nonneg (w : ℝ) (hw : w ∈ wide) : 0 ≤ p.pay l.B l.K w :=
  (sq_nonneg _).trans (l.error w hw)

include h in
theorem proj_total :
    (∫ w in J, ‖l.Q w‖^2) ≤ l.V^2 * (p.portion hs).L := by
  have hj : J ⊆ s.span := J_wide.trans (Part.span_wide h.early)
  have he := setIntegral_mono_set p.int (ae_restrict_of_forall_mem measurableSet_Ioi p.nn)
    (Eventually.of_forall hj)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he (sq_nonneg l.V))
  rw [← integral_const_mul]
  exact setIntegral_mono_on l.proj_int ((p.int.mono_set hj).const_mul _) measurableSet_Icc l.proj

include h in
theorem variance_bound :
    (d₁).η ≤ l.V * (√((d₁).η*(d₁).M) + √(a.δ*((d₁).E+(d₁).W)*(p.portion hs).L)) := by
  have he : (d₁).η = s.variance r.lam Z := s.variance_rotate (rotation n m Z) r.lam Z h.early
  rw [he]
  refine s.innovation_le r.lam X Z h.early l.Q l.P l.square l.probe_int l.proj_int
    l.test l.hV ?_ l.probe (l.proj_total h)
  exact (setIntegral_mono_on l.square (p.pay_int h.early l.B l.K) measurableSet_Icc
    (fun w hw => l.error w (J_wide hw))).trans
      ((p.pay_bound hs h.early l.hB l.hK l.nonneg).trans
        (mul_le_mul_of_nonneg_right l.priceV (d₁).M_nn))

include h in
theorem gap_bound :
    (∫ w in J, gap (s.risk r.lam X) (s.quick r.lam (principal n m Z)) w) ≤
      l.R*((d₁).M + (d₁).U + (d₁).η) := by
  rw [principal,quick_rotate]
  refine (setIntegral_mono_on (s.gap_int r.lam X Z h.early r.hlam.le h.acceleration)
    (p.pay_int h.early l.B l.K) measurableSet_Icc (fun w hw =>
      (s.mismatch r.lam X Z h.early w hw (l.Q w) (l.support w hw)).trans
        (l.error w (J_wide hw)))).trans ?_
  exact (p.pay_bound hs h.early l.hB l.hK l.nonneg).trans
    (mul_le_mul l.price ((le_add_of_nonneg_right (d₁).hU).trans
      (le_add_of_nonneg_right (d₁).hη)) (d₁).M_nn (zero_le_one.trans l.hR))

include h in
theorem signed_bound (g : Geometry (n := n) (m := m) (principal n m Z) c) :
    |(d₁).A| ≤ l.R*((∫ w in central, s.risk r.lam X w) + ((d₁).M + (d₁).U + (d₁).η)) := by
  have he : (d₁).E ≤ c.lowRate*((d₁).U+(d₁).η) := by
    have hu := low_bound h g
    rw [principal,rotated_power,rotated_cov] at hu
    exact hu
  rw [add_assoc (d₁).M]
  exact s.signed_cost hs X Z h.early h.acceleration l.hG l.hA (d₁).hE (d₁).M_nn
    (add_nonneg (d₁).hU (d₁).hη) l.bump (p.pay_int h.early l.B l.K)
    (fun w hw => l.nonneg w (J_wide hw)) l.turn
    (p.pay_bound hs h.early l.hB l.hK l.nonneg) he l.high l.slope l.low

include l h in
theorem separate (g : Geometry (n := n) (m := m) (principal n m Z) c)
    {P H I : ℝ} (hI : 1-ε/4 ≤ I)
    (hg : (1-a.δ')*H/P*I - a.δ'*((d₁).E+(d₁).W) ≤ (p.portion hs).L) :
    Nonempty (s.Separate a hs X Z (p.portion hs) c P H) :=
  ⟨⟨l.R,l.V,I,l.hR,l.hV,l.capV,l.capR,l.fastRate,l.lowRate,l.speed,
    l.gap_bound h,l.signed_bound h g,l.variance_bound h,hg,hI⟩⟩

end Local
end Six.SyncJoin.Setup
