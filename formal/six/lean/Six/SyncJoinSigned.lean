import Six.SyncJoinClocks

/-! The acceleration term of the entropy identity is supported on
the central interval. Its value is the bump times the entropy
variation in the high direct coordinates alone. -/

noncomputable section
namespace Six.SyncJoin.Setup
open MeasureTheory ProbabilityTheory Letters Letters.Channel Real Sync SyncGradient
  SyncComplement SyncSeparation Set
open scoped RealInnerProductSpace

variable {n m : ℕ} (s : Setup n m) {b : Base} {r : Margin b}
  (hs : ∀ i, AxisBound r (s.L i)) (X Z : Word (n+m)) (lam : ℝ)

def highMask : Axis → ℝ
  | Axis.low _ _ _ _ _ _ => 0
  | Axis.high => 1

def turn (w : ℝ) :=
  let c := clocks (full s.hd s.hdq lam s.L)
  perturb X.p Z.p (direct c X w) (opposite c Z w) (fun i => highMask (s.L i))

theorem signed_density :
    signedTerm s.hd s.hdq lam s.L X Z = fun w => bump w * s.turn X Z lam w := by
  funext w
  let c := clocks (full s.hd s.hdq lam s.L)
  let x := direct c X w
  have he (i : X.I) :
      (WithLp.toLp 2 (fun k => axisBump w (s.L k) * x i k) : Space (n+m)) =
      bump w • (WithLp.toLp 2 (fun k => highMask (s.L k) * x i k) : Space (n+m)) := by
    ext k
    change axisBump w (s.L k) * x i k = bump w * (highMask (s.L k) * x i k)
    cases s.L k <;> simp [axisBump,highMask]
  change perturb X.p Z.p x (opposite c Z w) (fun k => axisBump w (s.L k)) =
    bump w * perturb X.p Z.p x (opposite c Z w) (fun k => highMask (s.L k))
  simp only [perturb, he, real_inner_smul_right, mul_left_comm _ (bump w),
    ← Finset.mul_sum, integral_const_mul]

theorem signed_interval (h : s.early) :
    (s.path hs X Z).signed = ∫ w in central, bump w * s.turn X Z r.lam w := by
  change (∫ w in Ioi (log (s.d/s.q)), signedTerm s.hd s.hdq r.lam s.L X Z w) = _
  rw [signed_density]
  have hz (w : ℝ) (hw : w ∉ central) : bump w * s.turn X Z r.lam w = 0 := by
    have hu : bump w = 0 := by
      by_contra hn
      exact hw (Ioo_subset_Icc_self (bump_support (subset_tsupport bump hn)))
    rw [hu,zero_mul]
  have hu : central ⊆ Ioi (log (s.d/s.q)) := fun _ hw => (s.inside h (central_subset hw)).1
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero (fun w hw => hz w (mt (@hu w) hw))).trans
    (setIntegral_eq_integral_of_forall_compl_eq_zero hz).symm

theorem turn_integrable (h : s.early) :
    IntegrableOn (fun w => bump w * s.turn X Z lam w) central := by
  rw [← signed_density]
  exact (signedTerm_integrable s.hd s.hdq lam s.L X Z).mono_set
    (fun _ hw => (s.inside h (central_subset hw)).1)

theorem signed_profile (h : s.early) (hb : ∀ w ∈ J, r.lam*bump w ≤ 1/10)
    {diff Γ ΓA ΓL : ℝ → ℝ} {M G N R : ℝ}
    (hG : 0 ≤ G) (hN : 0 ≤ N) (hR : G ≤ R) (hM : G*M ≤ R)
    (hχ : ∀ w ∈ central, bump w ≤ G)
    (hd : ∀ w ∈ central, 0 ≤ diff w) (hg : ∀ w ∈ central, 0 ≤ Γ w)
    (hx : ∀ w ∈ central, s.turn X Z r.lam w =
      s.risk r.lam X w + diff w - (Γ w - ΓA w - ΓL w))
    (hi : IntegrableOn (fun w => diff w + Γ w + |ΓA w| + |ΓL w|) central)
    (hcost : (∫ w in central, diff w + Γ w + |ΓA w| + |ΓL w|) ≤ M*N) :
    |(s.path hs X Z).signed| ≤ R*((∫ w in central, s.risk r.lam X w) + N) := by
  rw [signed_interval s hs X Z h]
  exact signed_acceleration hG hN hR hM hχ
    (fun w hw => s.risk_nn r.lam X w (central_subset hw)) hd hg hx
    ((slow_integrable (s.risk_decay r.lam X h r.hlam.le hb)).mono_set central_subset)
    hi hcost (s.turn_integrable X Z r.lam h)

end Six.SyncJoin.Setup
