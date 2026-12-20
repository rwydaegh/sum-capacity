import Six.SyncJoinRate
import Six.SyncJoinProfile
import Six.SyncJoinSigned

/-! A projected density is charged against the square alone. The
posterior gap remains available after subtracting the projection.
The derivative argument uses that remainder plus the squared
clock discrepancy. -/

noncomputable section
namespace Six.SyncJoin.Setup
open MeasureTheory ProbabilityTheory Letters Letters.Channel Real Sync SyncGradient
  SyncComplement SyncSeparation Set Filter

variable {n m : ℕ} (s : Setup n m) {b : Base} {r : Margin b}
  (hs : ∀ i, AxisBound r (s.L i)) (X Z : Word (n+m)) (lam : ℝ)

def span := Ioi (log (s.d/s.q))

def density (w : ℝ) := remainder (s.run lam) X Z w

theorem density_eq : s.density X Z lam = remainder (clocks (full s.hd s.hdq lam s.L)) X Z :=
  remainder_on _ _ _ _

theorem density_int : IntegrableOn (s.density X Z lam) s.span := by
  rw [density_eq]
  exact remainder_integrable _ _ _

theorem gapCost_pos (w : ℝ) : 0 ≤ gapCost X Z (s.run lam) w := by
  have hp := posterior X.p Z.p (direct (s.run lam) X w) (opposite (s.run lam) Z w)
  unfold gapCost
  exact mul_nonneg (by positivity) (by linarith only [hp.1,hp.2])

structure Part where
  σ : ℝ
  q : ℝ → ℝ
  int : IntegrableOn q s.span
  nn : ∀ w ∈ s.span, 0 ≤ q w
  projected : ∀ w ∈ s.span, q w + gapCost X Z (s.run lam) w ≤ s.density X Z lam w

variable {s X Z lam}
namespace Part
variable (p : s.Part X Z lam)

def leftover (w : ℝ) := s.density X Z lam w - p.q w

def budget (w : ℝ) := p.leftover w + p.σ^2*SyncLabel.power s.L Z / 6

def pay (B K w : ℝ) := B*p.budget w - K*interactionRate X Z (s.run lam) w

theorem leftover_int : IntegrableOn p.leftover s.span := (s.density_int X Z lam).sub p.int

theorem gap_cost (w : ℝ) (hw : w ∈ s.span) : gapCost X Z (s.run lam) w ≤ p.leftover w :=
  le_sub_iff_add_le'.mpr (p.projected w hw)

theorem leftover_nn (w : ℝ) (hw : w ∈ s.span) : 0 ≤ p.leftover w :=
  (s.gapCost_pos X Z lam w).trans (p.gap_cost w hw)

theorem subloss (p : s.Part X Z r.lam) :
    (∫ w in s.span, p.leftover w) = (s.path hs X Z).loss - ∫ w in s.span, p.q w := by
  unfold leftover
  rw [integral_sub (s.density_int X Z r.lam) p.int,density_eq]
  rfl

def portion (p : s.Part X Z r.lam) : s.Portion hs X Z where
  L := ∫ w in s.span, p.q w
  σ := p.σ
  hL := setIntegral_nonneg measurableSet_Ioi p.nn
  cap := by
    apply sub_nonneg.mp
    rw [← p.subloss hs]
    exact setIntegral_nonneg measurableSet_Ioi p.leftover_nn

theorem span_wide (h : s.early) : wide ⊆ s.span :=
  fun _ hw => (s.inside_wide h hw).1

theorem budget_int (h : s.early) : IntegrableOn p.budget wide :=
  (p.leftover_int.mono_set (span_wide h)).add (integrableOn_const (by simp [wide]))

theorem budget_gap (h : s.early) (w : ℝ) (hw : w ∈ wide) :
    gapCost X Z (s.run lam) w ≤ p.budget w := by
  have hp : 0 ≤ SyncLabel.power s.L Z := by
    rw [SyncLabel.power_eq]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (Z.p.nonneg i) (sq_nonneg _)
  exact (p.gap_cost w (span_wide h hw)).trans (le_add_of_nonneg_right (by positivity))

theorem wide_width : volume.real wide ≤ 6 := by
  have hu : log (3/10) ≤ log 4 := log_le_log (by norm_num) (by norm_num)
  rw [wide,volume_real_Icc_of_le hu]
  linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4),
    one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 3/10)]

variable (p : s.Part X Z r.lam)
local notation "d₁" => s.stats hs X Z (p.portion hs)

theorem budget_total (h : s.early) : (∫ w in wide, p.budget w) ≤ (d₁).M := by
  have hl := setIntegral_mono_set p.leftover_int (ae_restrict_of_forall_mem measurableSet_Ioi p.leftover_nn)
    (Eventually.of_forall (span_wide h))
  rw [p.subloss hs] at hl
  have hc : IntegrableOn (fun _ => p.σ^2*SyncLabel.power s.L Z / 6) wide :=
    integrableOn_const (by simp [wide])
  unfold budget
  rw [integral_add (p.leftover_int.mono_set (span_wide h)) hc,setIntegral_const,smul_eq_mul]
  have hp : 0 ≤ SyncLabel.power s.L Z := (d₁).hE
  exact add_le_add hl (show volume.real wide * (p.σ^2*SyncLabel.power s.L Z / 6) ≤
    p.σ^2*SyncLabel.power s.L Z by
      linarith only [mul_le_mul_of_nonneg_right wide_width
        (mul_nonneg (sq_nonneg p.σ) hp)])

theorem pay_int (h : s.early) (B K : ℝ) : IntegrableOn (p.pay B K) J :=
  by
    have hu : IntegrableOn (p.pay B K) wide :=
      ((p.budget_int h).const_mul B).sub ((s.rate_integrable r.lam X Z h).const_mul K)
    exact hu.mono_set J_wide

theorem pay_bound (h : s.early) {B K : ℝ} (hb : 0 ≤ B) (hk : 0 ≤ K)
    (hp : ∀ w ∈ wide, 0 ≤ p.pay B K w) :
    (∫ w in J, p.pay B K w) ≤ (B+1000*K)*(d₁).M :=
  s.integrated r.lam X Z h (p.budget_int h)
    (fun w hw => (s.gapCost_pos X Z r.lam w).trans (p.budget_gap h w hw))
    (p.budget_total hs h) (p.budget_gap h) hb hk hp (p.pay_int h B K) (fun _ _ => le_rfl)

end Part
end Six.SyncJoin.Setup
