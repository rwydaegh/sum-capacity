import Six.SyncJoinInteraction
import Six.SyncJoinCutoff

/-! Localize the exact posterior information variation on the finite
clock. Only pointwise comparisons to the posterior gap and the
separate estimation errors survive in the conclusion. -/

noncomputable section
namespace Six.SyncJoin
open MeasureTheory ProbabilityTheory Letters Letters.Channel Letters.Entropy
  Real Sync SyncGradient Finset Set Filter SyncSeparation

section General
variable {n : ℕ} (X Z : Word n) {A B : ℝ} (C : Fin n → Clock A B)

theorem weightedRisk_cont {U V : ℝ → Fin n → ℝ}
    (hd : ∀ w ∈ wide, ∀ i, HasDerivAt (fun z => U z i) (V w i * U w i) w)
    (hp : ∀ w ∈ wide, ∀ i, 0 < U w i)
    (hc : ∀ i, ContinuousOn (fun w => V w i) wide) :
    ContinuousOn (fun w => weightedRisk X (U w) (V w)) wide := by
  unfold weightedRisk
  refine continuousOn_finsetSum _ fun i _ => (hc i).mul (ContinuousOn.div ?_ ?_ ?_)
  · exact fun w hw => (MMSE.M_derivative (axes n) X.p X.X i (hd w hw)
      (hp w hw)).continuousAt.continuousWithinAt
  · exact fun w hw => (hd w hw i).continuousAt.continuousWithinAt
  · exact fun w hw => (hp w hw i).ne'

theorem powerRate_cont : ContinuousOn (powerRate C X Z) (Icc A B) := by
  have he {ι : Type} [Fintype ι] (p : Law ι) {U : ℝ → ι → Space n}
      (hu : ContinuousOn U (Icc A B)) (i : Fin n) :
      ContinuousOn (fun w => energy p (U w) i) (Icc A B) := by
    unfold energy
    exact continuousOn_finsetSum _ fun a _ => continuousOn_const.mul
      (((PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) i).comp_continuousOn
        (continuousOn_pi.mp hu a)).pow 2)
  unfold powerRate
  exact continuousOn_finsetSum _ fun i _ => (C i).rate_cont.mul
    ((continuousOn_const.add (((C i).h_cont.pow 2).mul (he X.p (direct_cont C X) i))).add
      (((C i).s_cont.pow 2).mul (he Z.p (opposite_cont C Z) i)))

theorem interactionRate_int (h : wide ⊆ Ioo A B) (hr : IntegrableOn (remainder C X Z) wide) :
    IntegrableOn (interactionRate X Z C) wide := by
  have hu : wide ⊆ Icc A B := h.trans Ioo_subset_Icc_self
  have hx := weightedRisk_cont X (U := fun w i => (C i).k w) (V := fun w i => speed (C i) w)
    (fun _ hw i => k_deriv (C i) (h hw)) (fun w hw i => (C i).k_pos w (hu hw))
    (fun i => (((C i).rate_cont.mul ((continuousOn_const.add (C i).h_cont).pow 2)).add
      (C i).acc_cont).mono hu)
  have hz := weightedRisk_cont Z (U := fun w i => (C i).s w)
    (V := fun w i => (C i).rate w * (1+(C i).s w)^2)
    (fun _ hw i => s_deriv_clock (C i) (h hw)) (fun w hw i => (C i).s_pos w (hu hw))
    (fun i => ((C i).rate_cont.mul ((continuousOn_const.add (C i).s_cont).pow 2)).mono hu)
  have hw : IsCompact wide := isCompact_Icc
  exact ((hx.add hz).integrableOn_compact hw).add
    ((hr.sub (((acceleration_cont C X Z).mono hu).integrableOn_compact hw)).sub
      (((powerRate_cont X Z C).mono hu).integrableOn_compact hw))

def gapCost (w : ℝ) :=
  (exp w)^2/(1+exp w)^2 * gamma X.p Z.p (direct C X w) (opposite C Z w)

theorem dependence_cost {w : ℝ} (hw : w ∈ wide) :
    0 ≤ dependence X Z C w ∧ dependence X Z C w ≤ 50 * gapCost X Z C w := by
  have hp := posterior X.p Z.p (direct C X w) (opposite C Z w)
  have hc : 0 ≤ gamma X.p Z.p (direct C X w) (opposite C Z w) :=
    by linarith only [hp.1,hp.2]
  have he : 3/10 ≤ exp w := (log_le_iff_le_exp (by norm_num)).mp hw.1
  have hv : 1/25 ≤ (exp w)^2/(1+exp w)^2 := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith only [he, sq_nonneg (exp w-3/10)]
  refine ⟨hp.1,hp.2.trans ?_⟩
  unfold gapCost
  linarith only [mul_le_mul_of_nonneg_right hv hc]

end General
namespace Setup
variable {n m : ℕ} (s : Setup n m) (lam : ℝ) (X Z : Word (n+m))

theorem inside_wide (h : s.early) :
    wide ⊆ Ioo (log (s.d/s.q)) (log (19/5)+1) := by
  intro w hw
  refine ⟨lt_of_lt_of_le h hw.1, hw.2.trans_lt ?_⟩
  have ha : log 4 - log (19/5) < 1 := by
    rw [← log_div (by norm_num) (by norm_num)]
    exact lt_of_le_of_lt (log_le_sub_one_of_pos (by norm_num)) (by norm_num)
  linarith only [ha]

theorem rate_integrable (h : s.early) :
    IntegrableOn (interactionRate X Z (s.run lam)) wide := by
  refine interactionRate_int X Z (s.run lam) (s.inside_wide h) ?_
  unfold run
  rw [remainder_on]
  exact (remainder_integrable _ _ _).mono_set (fun _ hw => (s.inside_wide h hw).1)

theorem integrated (h : s.early) {L Y : ℝ → ℝ} {M B K : ℝ}
    (hi : IntegrableOn L wide) (hn : ∀ w ∈ wide, 0 ≤ L w)
    (hc : (∫ w in wide, L w) ≤ M)
    (hg : ∀ w ∈ wide, gapCost X Z (s.run lam) w ≤ L w)
    (hb : 0 ≤ B) (hk : 0 ≤ K)
    (hp : ∀ w ∈ wide, 0 ≤ B*L w - K*interactionRate X Z (s.run lam) w)
    (hy : IntegrableOn Y J)
    (he : ∀ w ∈ J, Y w ≤ B*L w - K*interactionRate X Z (s.run lam) w) :
    (∫ w in J, Y w) ≤ (B+1000*K)*M := by
  refine localize hi hn hc (fun _ hw => dependence_deriv X Z _ (s.inside_wide h hw))
    (s.rate_integrable lam X Z h) ?_ hb hk hp hy he
  intro w hw
  have ht := dependence_cost X Z (s.run lam) hw
  exact ⟨ht.1,ht.2.trans (mul_le_mul_of_nonneg_left (hg w hw) (by norm_num))⟩

end Setup
end Six.SyncJoin
