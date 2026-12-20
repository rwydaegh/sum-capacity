import Six.SyncJoinDensity
import Six.SyncJoinFields

/-! Integrated innovation estimate with a projected test chosen
pointwise. Only the squared projected loss must be integrable.
The auxiliary Gaussian can therefore be kept inside the projection. -/

noncomputable section
namespace Six.SyncJoin
open MeasureTheory ProbabilityTheory Letters Letters.Channel Real Sync SyncGradient
  SyncComplement SyncSeparation Set Filter
open scoped RealInnerProductSpace

theorem measure_J : volume.real J ≤ 6 := by
  have he := measureReal_mono (μ := volume) J_wide (by simp [wide])
  exact he.trans Setup.Part.wide_width

theorem sqrt_cost {F : ℝ → ℝ} (hi : IntegrableOn F J) (hn : ∀ w ∈ J, 0 ≤ F w) :
    IntegrableOn (fun w => √(F w)) J ∧ (∫ w in J, √(F w))^2 ≤ 6 * ∫ w in J, F w := by
  have hc : IntegrableOn (fun _ => (1:ℝ)) J := integrableOn_const (by simp [J])
  have hs : IntegrableOn (fun w => √(F w)) J := by
    refine (hi.fun_add hc).mono' hi.aemeasurable.sqrt.aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Icc ?_)
    intro w hw
    rw [norm_eq_abs,abs_of_nonneg (sqrt_nonneg _)]
    linarith only [sq_nonneg (√(F w) - 1/2),sq_sqrt (hn w hw)]
  refine ⟨hs,?_⟩
  let t := ∫ w in J, √(F w)
  have hc' : IntegrableOn (fun _ => (t/6)^2) J := integrableOn_const (by simp [J])
  have hp : 0 ≤ ∫ w in J, F w - (t/3)*√(F w) + (t/6)^2 := by
    refine setIntegral_nonneg measurableSet_Icc fun w hw => ?_
    linarith only [sq_nonneg (√(F w)-t/6),sq_sqrt (hn w hw)]
  have hs' := hs.const_mul (t/3)
  rw [integral_add (hi.sub' hs') hc',integral_sub hi hs',integral_const_mul,
    setIntegral_const,smul_eq_mul] at hp
  unfold t at *
  linarith only [hp,mul_le_mul_of_nonneg_right measure_J
    (sq_nonneg ((∫ w in J, √(F w))/6))]

theorem innovation_point {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {U Y Q : E} {F C : ℝ} (he : ⟪U,Y⟫ = ‖U‖^2)
    (hy : ‖Y-Q‖^2 ≤ F) (hp : ⟪U,Q⟫ ≤ √C) :
    ‖U‖^2 ≤ F + 2*√C := by
  have hh := sq_nonneg ‖U-(Y-Q)‖
  rw [norm_sub_sq_real,inner_sub_right,he] at hh
  linarith only [hh,hy,hp]

theorem variance_total {U F q : ℝ → ℝ} {M D L : ℝ}
    (hi : IntegrableOn U J) (hf : IntegrableOn F J)
    (hq : IntegrableOn q J) (hn : ∀ w ∈ J, 0 ≤ q w)
    (hU : 0 ≤ ∫ w in J, U w) (hD : 0 ≤ D) (hM : 0 ≤ M)
    (he : ∀ w ∈ J, U w ≤ F w + 2*√(D/6*(100*q w)))
    (hF : (∫ w in J, F w) ≤ 7000^2 * M)
    (hL : (∫ w in J, q w) ≤ L) :
    (∫ w in J, U w) ≤ 7000 * (√((∫ w in J,U w)*M) + √(D*L)) := by
  have hq' : IntegrableOn (fun w => D/6*(100*q w)) J := (hq.const_mul 100).const_mul _
  have hs := sqrt_cost hq' (fun w hw => mul_nonneg (by positivity)
    (mul_nonneg (by norm_num) (hn w hw)))
  have ht : (∫ w in J, U w) ≤ ∫ w in J, F w + 2*√(D/6*(100*q w)) :=
    setIntegral_mono_on hi (hf.fun_add (hs.1.const_mul 2)) measurableSet_Icc he
  rw [integral_add hf (hs.1.const_mul 2),integral_const_mul] at ht
  have hroot : (∫ w in J, √(D/6*(100*q w))) ≤ 10*√(D*L) := by
    apply le_of_sq_le_sq _ (by positivity)
    refine hs.2.trans ?_
    have hl := (setIntegral_nonneg measurableSet_Icc hn (μ := volume)).trans hL
    rw [integral_const_mul,integral_const_mul,mul_pow,sq_sqrt (mul_nonneg hD hl)]
    linarith only [mul_le_mul_of_nonneg_left hL hD]
  by_cases hu : (∫ w in J, U w) ≤ 7000^2 * M
  · have hh : (∫ w in J,U w) ≤ 7000*√((∫ w in J,U w)*M) := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow,sq_sqrt (mul_nonneg hU hM)]
      linarith only [mul_le_mul_of_nonneg_left hu hU]
    linarith only [hh,sqrt_nonneg (D*L)]
  · have hh : 7000^2*M ≤ 7000*√((∫ w in J,U w)*M) := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow 7000 (√_),sq_sqrt (mul_nonneg hU hM)]
      linarith only [mul_le_mul_of_nonneg_right (le_of_not_ge hu) hM]
    linarith only [ht,hroot,hF,hh,sqrt_nonneg (D*L)]

end Six.SyncJoin
