import Six.SyncJoinSigned
import Six.SyncJoinCutoff

/-! A pointwise estimate of the high posterior variation against the
separate MMSE controls the signed integral. The same nonnegative
density can be used to control the common-noise error. -/

noncomputable section
namespace Six.SyncJoin.Setup
open MeasureTheory ProbabilityTheory Letters Letters.Channel Real Sync SyncGradient
  SyncComplement SyncSeparation Set Filter

variable {n m : ℕ} (s : Setup n m) {b : Base} {r : Margin b}
  (hs : ∀ i, AxisBound r (s.L i)) (X Z : Word (n+m))

theorem signed_pay (h : s.early) (hb : ∀ w ∈ J, r.lam*bump w ≤ 1/10)
    {G A : ℝ} {F : ℝ → ℝ} (hg : 0 ≤ G) (ha : 0 ≤ A)
    (hc : ∀ w ∈ central, bump w ≤ G)
    (hi : IntegrableOn F J) (hf : ∀ w ∈ J, 0 ≤ F w)
    (hx : ∀ w ∈ central, |s.turn X Z r.lam w - s.risk r.lam X w| ≤ F w + A) :
    |(s.path hs X Z).signed| ≤
      G*((∫ w in central, s.risk r.lam X w) + (∫ w in J, F w) + A) := by
  have hr := (slow_integrable (s.risk_decay r.lam X h r.hlam.le hb)).mono_set central_subset
  have hj := hi.mono_set central_subset
  have hA : IntegrableOn (fun _ => A) central := integrableOn_const (by simp [central])
  have ht : (∫ w in central, ‖bump w * s.turn X Z r.lam w‖) ≤
      ∫ w in central, G * (s.risk r.lam X w + F w + A) := by
    refine setIntegral_mono_on (s.turn_integrable X Z r.lam h).norm
      (((hr.fun_add hj).fun_add hA).const_mul G) measurableSet_Icc ?_
    intro w hw
    rw [norm_eq_abs,abs_mul,abs_of_nonneg (bump_nonneg _)]
    refine mul_le_mul (hc w hw) ?_ (abs_nonneg _) hg
    apply abs_le.mpr
    constructor <;> linarith only [(abs_le.mp (hx w hw)).1,(abs_le.mp (hx w hw)).2,
      s.risk_nn r.lam X w (central_subset hw)]
  have he := setIntegral_mono_set hi (ae_restrict_of_forall_mem measurableSet_Icc hf)
    (Eventually.of_forall central_subset)
  have hl : volume.real central ≤ 1 := by
    rw [central,volume_real_Icc_of_le (log_nonneg (by norm_num)),sub_zero]
    linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3/2)]
  rw [integral_const_mul,integral_add (hr.fun_add hj) hA,integral_add hr hj,setIntegral_const,
    smul_eq_mul] at ht
  rw [s.signed_interval hs X Z h, ← norm_eq_abs]
  exact (norm_integral_le_integral_norm _).trans (ht.trans
    (mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl he)
      (mul_le_of_le_one_left ha hl)) hg))

theorem signed_cost (h : s.early) (hb : ∀ w ∈ J, r.lam*bump w ≤ 1/10)
    {G A M H E R K L : ℝ} {F : ℝ → ℝ}
    (hg : 0 ≤ G) (ha : 0 ≤ A) (he : 0 ≤ E) (hm : 0 ≤ M) (hh : 0 ≤ H)
    (hc : ∀ w ∈ central, bump w ≤ G)
    (hi : IntegrableOn F J) (hf : ∀ w ∈ J, 0 ≤ F w)
    (hx : ∀ w ∈ central, |s.turn X Z r.lam w - s.risk r.lam X w| ≤ F w + A*E)
    (hF : (∫ w in J, F w) ≤ K*M) (hE : E ≤ L*H)
    (hr : G ≤ R) (hk : G*K ≤ R) (hL : G*A*L ≤ R) :
    |(s.path hs X Z).signed| ≤ R*((∫ w in central, s.risk r.lam X w) + (M + H)) := by
  have hu : 0 ≤ ∫ w in central, s.risk r.lam X w :=
    setIntegral_nonneg measurableSet_Icc fun w hw => s.risk_nn r.lam X w (central_subset hw)
  refine (s.signed_pay hs X Z h hb hg (mul_nonneg ha he) hc hi hf hx).trans ?_
  linarith only [mul_le_mul_of_nonneg_right hr hu,mul_le_mul_of_nonneg_left hF hg,
    mul_le_mul_of_nonneg_right hk hm,mul_le_mul_of_nonneg_left hE (mul_nonneg hg ha),
    mul_le_mul_of_nonneg_right hL hh]

end Six.SyncJoin.Setup
