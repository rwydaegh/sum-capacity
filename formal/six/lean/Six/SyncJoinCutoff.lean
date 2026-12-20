import Six.SyncJoinClocks

/-! Localize a derivative estimate to the central heat interval.
We select a right endpoint where the interaction information is
small by averaging the error budget between heats 3.8 and 4.
Nonnegativity at the left endpoint suffices. -/

noncomputable section
namespace Six.SyncJoin
open MeasureTheory Real Set Filter SyncSeparation

def wide := Icc (log (3/10)) (log 4)
def tail := Icc (log (19/5)) (log 4)

theorem tail_width : (1:ℝ)/20 ≤ log 4 - log (19/5) := by
  rw [← log_div (by norm_num) (by norm_num)]
  exact le_trans (by norm_num) (one_sub_inv_le_log_of_pos (by norm_num))

theorem start_le : log (3/10) ≤ log (19/5) :=
  log_le_log (by norm_num) (by norm_num)

theorem J_wide : J ⊆ wide :=
  Icc_subset_Icc le_rfl (log_le_log (by norm_num) (by norm_num))

theorem tail_wide : tail ⊆ wide := Icc_subset_Icc start_le le_rfl

variable {L Y F D : ℝ → ℝ} {M B K : ℝ}

theorem tail_point (hi : IntegrableOn L wide) (hn : ∀ w ∈ wide, 0 ≤ L w)
    (h : (∫ w in wide, L w) ≤ M) :
    ∃ t ∈ tail, L t ≤ 20 * M := by
  have hw : 0 < log 4 - log (19/5) := lt_of_lt_of_le (by norm_num) tail_width
  have hv : volume.real tail = log 4 - log (19/5) := volume_real_Icc_of_le (sub_pos.mp hw).le
  have hm : volume tail ≠ 0 := by
    rw [tail, Real.volume_Icc]
    exact (ENNReal.ofReal_pos.mpr hw).ne'
  obtain ⟨t,ht,hu⟩ := exists_le_setAverage hm (by simp [tail]) (hi.mono_set tail_wide)
  have he : (∫ w in tail, L w) ≤ M :=
    (setIntegral_mono_set hi (ae_restrict_of_forall_mem measurableSet_Icc hn)
      (Eventually.of_forall tail_wide)).trans h
  rw [setAverage_eq,smul_eq_mul,hv,← div_eq_inv_mul] at hu
  have hs := (le_div_iff₀ hw).mp hu
  exact ⟨t,ht,by linarith only [hs,he,mul_le_mul_of_nonneg_left tail_width (hn t (tail_wide ht))]⟩

/-- D is the negative derivative of the interaction information.
L pays for the rate-weighted posterior gap together with the
squared difference of the logarithmic speeds. -/
theorem localize (hi : IntegrableOn L wide) (hn : ∀ w ∈ wide, 0 ≤ L w)
    (h : (∫ w in wide, L w) ≤ M)
    (hd : ∀ w ∈ wide, HasDerivAt F (-D w) w) (hdi : IntegrableOn D wide)
    (hf : ∀ w ∈ wide, 0 ≤ F w ∧ F w ≤ 50*L w)
    (hb : 0 ≤ B) (hk : 0 ≤ K) (hp : ∀ w ∈ wide, 0 ≤ B*L w - K*D w)
    (hy : IntegrableOn Y J) (he : ∀ w ∈ J, Y w ≤ B*L w - K*D w) :
    (∫ w in J, Y w) ≤ (B+1000*K)*M := by
  obtain ⟨t,ht,hsmall⟩ := tail_point hi hn h
  let u := log (3/10)
  have hut : u ≤ t := start_le.trans ht.1
  have hu : Icc u t ⊆ wide := Icc_subset_Icc le_rfl ht.2
  have hj : J ⊆ Icc u t := Icc_subset_Icc le_rfl ht.1
  have hL := hi.mono_set hu
  have hD := hdi.mono_set hu
  have hder : ∫ w in Icc u t, D w = F u - F t := by
    have hc : ContinuousOn F (Icc u t) :=
      fun w hw => (hd w (hu hw)).continuousAt.continuousWithinAt
    have hi' : IntervalIntegrable (fun w => -D w) volume u t :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hut).mpr
        (hD.neg.mono_set Ioc_subset_Icc_self)
    have hft := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hut hc
      (fun w hw => hd w (hu (Ioo_subset_Icc_self hw))) hi'
    rw [intervalIntegral.integral_of_le hut, integral_neg] at hft
    rw [integral_Icc_eq_integral_Ioc]
    linarith only [hft]
  have hcost : (∫ w in Icc u t, L w) ≤ M :=
    (setIntegral_mono_set hi (ae_restrict_of_forall_mem measurableSet_Icc hn)
      (Eventually.of_forall hu)).trans h
  let G := fun w => B*L w - K*D w
  have hG : IntegrableOn G (Icc u t) := (hL.const_mul B).sub (hD.const_mul K)
  have hm : (∫ w in J, Y w) ≤ ∫ w in Icc u t, G w :=
    (setIntegral_mono_on hy (hG.mono_set hj) measurableSet_Icc he).trans
      (setIntegral_mono_set hG (ae_restrict_of_forall_mem measurableSet_Icc
        (fun w hw => hp w (hu hw))) (Eventually.of_forall hj))
  refine hm.trans ?_
  unfold G
  rw [integral_sub (hL.const_mul B) (hD.const_mul K),integral_const_mul,
    integral_const_mul,hder]
  have hx : F t - F u ≤ 1000*M := by
    linarith only [(hf t (tail_wide ht)).2,(hf u (hu (left_mem_Icc.mpr hut))).1,hsmall]
  linarith only [mul_le_mul_of_nonneg_left hcost hb,mul_le_mul_of_nonneg_left hx hk]

end Six.SyncJoin
