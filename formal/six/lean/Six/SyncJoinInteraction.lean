import Six.SyncJoinClocks
import Six.SyncPosterior

/-! Differentiate the posterior interaction information along the
actual diagonal clock. Each separate entropy variation is the
corresponding logarithmic heat rate times its normalized posterior
variance. The joint variation includes the full square and the signed
acceleration, with the same signs as the two endpoint formula. -/

noncomputable section
namespace Six.SyncJoin

open MeasureTheory ProbabilityTheory Letters Letters.Channel Letters.Entropy
  Real Sync SyncGradient Finset Set Filter
open scoped RealInnerProductSpace

variable {n : ℕ} (X Z : Word n)

theorem centers_normalized (u : Fin n → ℝ) (hu : ∀ i, 0 < u i) :
    FineDiagonal.centers (axes n) X.X u = normalized X u := by
  funext a
  ext i
  change FineDiagonal.centers (axes n) X.X u a i = invStd (u i) * X.X a i
  rw [invStd_eq (hu i)]
  simpa only [FineDiagonal.centers, axes, EuclideanSpace.basisFun_inner] using
    FineRotation.diag_inner (axes n) (fun j => (√(u j))⁻¹) i (X.X a)

def weightedRisk (u v : Fin n → ℝ) :=
  ∑ i, v i * (MMSE.M (axes n) X.p X.X u i / u i)

theorem normalized_deriv {T : ℝ → Fin n → ℝ} {w : ℝ} {v : Fin n → ℝ}
    (hd : ∀ i, HasDerivAt (fun z => T z i) (v i * T w i) w) (hp : ∀ i, 0 < T w i) :
    HasDerivAt (fun z => 2 * entropy X.p (normalized X (T z))) (-weightedRisk X (T w) v) w := by
  have he := HeatBlocks.H_derivative (axes n) X.p X.X hd hp
  have hl : HasDerivAt (fun z => ∑ i, log (T z i)) (∑ i, v i) w := by
    refine HasDerivAt.fun_sum fun i _ => ?_
    exact ((hd i).log (hp i).ne').congr_deriv (mul_div_cancel_right₀ _ (hp i).ne')
  let C := (Module.finrank ℝ (Space n) : ℝ) * (1 + log (2 * π))
  refine (((he.sub hl).add_const C).congr_deriv ?_).congr_of_eventuallyEq ?_
  · rw [← sum_sub_distrib, weightedRisk, ← sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [M_eq (axes n) X.p X.X (T w) i (hp i)]
    have hi := hp i
    field_simp
    ring
  · have hpos : ∀ᶠ z in nhds w, ∀ i, 0 < T z i :=
      eventually_all.mpr fun i => (hd i).continuousAt.eventually (lt_mem_nhds (hp i))
    filter_upwards [hpos] with z hz
    simp only [Pi.sub_apply,HeatBlocks.H,centers_normalized X _ hz,C]
    ring

variable {A B : ℝ} (C : Fin n → Clock A B)

def dependence (w : ℝ) := interaction X.p Z.p (direct C X w) (opposite C Z w)

def interactionRate (w : ℝ) :=
  weightedRisk X (fun i => (C i).k w) (fun i => speed (C i) w) +
  weightedRisk Z (fun i => (C i).s w) (fun i => (C i).rate w * (1+(C i).s w)^2) +
  (remainder C X Z w - acceleration C X Z w - powerRate C X Z w)

theorem dependence_deriv {w : ℝ} (hw : w ∈ Ioo A B) :
    HasDerivAt (dependence X Z C) (-interactionRate X Z C w) w := by
  have hx := normalized_deriv X (T := fun z i => (C i).k z) (v := fun i => speed (C i) w)
    (fun i => k_deriv (C i) hw) (fun i => (C i).k_pos w (Ioo_subset_Icc_self hw))
  have hz := normalized_deriv Z (T := fun z i => (C i).s z)
    (v := fun i => (C i).rate w * (1+(C i).s w)^2)
    (fun i => s_deriv_clock (C i) hw) (fun i => (C i).s_pos w (Ioo_subset_Icc_self hw))
  have hy := reading_entropy_deriv C X Z hw
  refine ((((hx.add hz).sub hy).sub_const (2 * entropy X.p (0 : X.I → Space n))).congr_deriv ?_).congr_of_eventuallyEq ?_
  · unfold interactionRate
    ring
  · refine Eventually.of_forall fun v => ?_
    simp only [dependence, interaction, direct, opposite, reading, Pi.sub_apply, Pi.add_apply]
    ring

theorem dependence_le {w : ℝ} (hw : w ∈ Icc A B) :
    0 ≤ dependence X Z C w ∧
    (exp w)^2 / (1 + exp w)^2 * dependence X Z C w ≤ 2 * remainder C X Z w :=
  ⟨(posterior _ _ _ _).1, interaction_le_loss _ _ _ _ _ _ _ _
    (fun i => (C i).matching w hw) (fun i => (C i).rate_nonneg w hw) (by positivity)⟩

end Six.SyncJoin
