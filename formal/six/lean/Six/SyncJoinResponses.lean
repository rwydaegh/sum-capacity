import Six.SyncJoinRegression
import Six.SyncJoinInteraction

/-! Express both separate residuals in terms of the posterior means
of their own standardized inputs. The fresh probe noise is absent
at this stage. -/

noncomputable section
namespace Six.SyncJoin
open MeasureTheory ProbabilityTheory Letters Letters.Channel Letters.Entropy
  Letters.InformationDerivative Letters.ShiftLaw MMSE Real Finset Filter Sync
  SyncGradient HeatBlocks FineDiagonal
open scoped RealInnerProductSpace

variable {n : ℕ} (X : Word n) (S : Fin n → ℝ) (i : Fin n)
local notation "γ" => stdGaussian (Space n)
local notation "v" => centers (axes n) X.X S

theorem error_axis_ae (a : X.I) :
    ⇑(errorAxis X S i a) =ᵐ[γ] fun w => axis (axes n) X.p v i a w :=
  (axis_lp (axes n) X.p v i a).coeFn_toLp

theorem error_obs_ae (a : X.I) :
    ⇑(errorObs X S i a) =ᵐ[γ] fun w => ⟪axes n i,v a+w⟫ :=
  (((memLp_const (v a)).add (IsGaussian.memLp_two_id (μ := γ))).continuousLinearMap_comp
    (innerSL ℝ (axes n i))).coeFn_toLp

theorem estimate_axis (a : X.I) (w : Space n) :
    ⟪axes n i,mean X.p v (v a+w) v⟫ =
      MMSE.estimate X.p v (fun j => v j i) (v a+w) := by
  rw [axes,EuclideanSpace.basisFun_inner]
  change EuclideanSpace.proj i (∑ j, post X.p v (v a+w) j • v j) = _
  rw [map_sum]
  exact sum_congr rfl fun _ _ => rfl

theorem axis_minus_obs (a : X.I) :
    errorAxis X S i a - errorObs X S i a = -fit X.p v (fun j => v j i) a := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_sub (errorAxis X S i a) (errorObs X S i a),error_axis_ae X S i a,
    error_obs_ae X S i a,Lp.coeFn_neg (fit X.p v (fun j => v j i) a),
    fit_ae X.p v (fun j => v j i) a] with w hw h₁ h₂ h₃ h₄
  rw [hw,h₃,Pi.sub_apply,Pi.neg_apply,h₁,h₂,h₄,axis,score_eq,inner_sub_right,estimate_axis]
  ring

theorem obs_minus_noise (a : X.I) :
    errorObs X S i a - errorNoise i = datum n (v a i) := by
  apply Lp.ext
  have hn : ⇑(errorNoise i) =ᵐ[γ] fun w => ⟪axes n i,w⟫ := (noise_lp (axes n) i).coeFn_toLp
  filter_upwards [Lp.coeFn_sub (errorObs X S i a) (errorNoise i),error_obs_ae X S i a,
    hn,datum_ae n (v a i)] with w hw h₁ h₂ h₃
  rw [hw,h₃,Pi.sub_apply,h₁,h₂,inner_add_right,add_sub_cancel_right,
    axes,EuclideanSpace.basisFun_inner]

theorem first_response (h : ℝ) (a : X.I) :
    firstError X S i h a =
      datum n (v a i) - (1+h) • fit X.p v (fun j => v j i) a := by
  have hu := axis_minus_obs X S i a
  rw [firstError,hu,← obs_minus_noise,← sub_add_cancel (errorAxis X S i a) (errorObs X S i a),hu]
  module

theorem second_response (a : X.I) :
    secondError X S i a =
      datum n (v a i) + errorNoise i - (1+S i) • fit X.p v (fun j => v j i) a := by
  rw [← obs_minus_noise,sub_add_cancel]
  apply Lp.ext
  filter_upwards [Lp.coeFn_sub (errorObs X S i a) ((1+S i) • fit X.p v (fun j => v j i) a),
    error_obs_ae X S i a, Lp.coeFn_smul (1+S i) (fit X.p v (fun j => v j i) a),
    fit_ae X.p v (fun j => v j i) a,second_ae X S i a] with w hw h₁ h₂ h₃ h₄
  rw [hw,h₄,Pi.sub_apply,h₁,h₂,Pi.smul_apply,h₃,smul_eq_mul,R_mean,estimate_axis]

theorem first_normal (hs : ∀ j, 0 < S j) (h : ℝ) (a : X.I) :
    firstError X S i h a =
      datum n (normalized X S a i) - (1+h) •
        fit X.p (normalized X S) (fun j => normalized X S j i) a := by
  rw [first_response,centers_normalized X S hs]

theorem second_normal (hs : ∀ j, 0 < S j) (a : X.I) :
    secondError X S i a =
      datum n (normalized X S a i) + errorNoise i - (1+S i) •
        fit X.p (normalized X S) (fun j => normalized X S j i) a := by
  rw [second_response,centers_normalized X S hs]

end Six.SyncJoin
