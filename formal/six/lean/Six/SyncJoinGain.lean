import Six.SyncJoinProfile

/-! Lower bound for the projected loss integrated over the gain
window. The Hilbert norm may include the auxiliary Gaussian probe.
The estimator bound is charged once over the entire interval. -/

noncomputable section
namespace Six.SyncJoin
open MeasureTheory ProbabilityTheory Real Filter Set SyncComplement
open scoped RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {b : Base} {r : Margin b} {ε : ℝ} (a : Accuracy r ε)
    {q g : ℝ → ℝ} {S I : Set ℝ} {P H D C : ℝ}

theorem projection_norm (Y Z : E) :
    (1-a.δ')*‖Y‖^2 - ‖Z‖^2 / a.δ' ≤ ‖Y-Z‖^2 := by
  have ht := sq_nonneg ‖a.δ' • Y - Z‖
  rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    real_inner_smul_left] at ht
  rw [norm_sub_sq_real]
  apply le_of_mul_le_mul_left _ a.hδ'
  rw [mul_sub a.δ' ((1-a.δ')*_),mul_div_cancel₀ _ a.hδ'.ne']
  linarith only [ht,mul_nonneg a.hδ'.le (sq_nonneg ‖Z‖)]

theorem projected_density (Y Z : ℝ → E)
    (hi : MeasurableSet I) (hs : MeasurableSet S) (his : I ⊆ S)
    (hq : IntegrableOn q S) (hn : ∀ w ∈ S, 0 ≤ q w)
    (hg : IntegrableOn g I) (hz : IntegrableOn (fun w => ‖Z w‖^2) I)
    (hd : 0 ≤ D)
    (hproj : ∀ w ∈ I, ‖Y w - Z w‖^2 ≤ q w)
    (hscore : ∀ w ∈ I, g w / P * (H-C*D) ≤ ‖Y w‖^2)
    (hprobe : (∫ w in I, ‖Z w‖^2) ≤ a.δ'^2/2 * D)
    (href : (1-a.δ')*((∫ w in I, g w)/P)*C ≤ a.δ'/2) :
    (1-a.δ')*H/P*(∫ w in I, g w) - a.δ'*D ≤ ∫ w in S, q w := by
  have hp : 0 < 1-a.δ' := by linarith only [a.hε',a.probe]
  have hu : (∫ w in I, (1-a.δ')*(g w / P * (H-C*D)) - ‖Z w‖^2 / a.δ') ≤
      ∫ w in S, q w := by
    refine le_trans ?_ (setIntegral_mono_set hq (ae_restrict_of_forall_mem hs hn)
      (Eventually.of_forall his))
    have hh := ((hg.div_const P).mul_const (H-C*D)).const_mul (1-a.δ')
    refine setIntegral_mono_on (hh.sub (hz.div_const a.δ')) (hq.mono_set his) hi ?_
    intro w hw
    exact (sub_le_sub (mul_le_mul_of_nonneg_left (hscore w hw) hp.le) le_rfl).trans
      ((projection_norm a (Y w) (Z w)).trans (hproj w hw))
  have hh : IntegrableOn (fun w => (1-a.δ')*(g w/P*(H-C*D))) I :=
    ((hg.div_const P).mul_const (H-C*D)).const_mul (1-a.δ')
  rw [integral_sub hh (hz.div_const a.δ'),integral_const_mul,integral_mul_const,
    integral_div,integral_div] at hu
  have hZ : (∫ w in I, ‖Z w‖^2) / a.δ' ≤ a.δ'/2 * D :=
    (div_le_iff₀ a.hδ').mpr (by linarith only [hprobe])
  refine le_trans ?_ hu
  have he := mul_le_mul_of_nonneg_right href hd
  simp only [div_eq_mul_inv] at he hZ ⊢
  linarith only [he,hZ]

end Six.SyncJoin
