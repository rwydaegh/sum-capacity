import Six.SyncJoinTransfer
import Six.SyncJoinRotation
import Six.SyncJoinAttenuation
import Six.SyncJoinCharge

/-! The full innovation estimate against the physical projection.
The averaged posterior uses the Gaussian contraction. The second
term is the displaced input estimated from the heated reading. -/

noncomputable section
namespace Six.SyncJoin.Setup
open MeasureTheory ProbabilityTheory Letters Letters.Channel Letters.Entropy
  Letters.ShiftLaw MMSE Real Finset Filter Sync SyncGradient SyncComplement SyncSeparation
open scoped RealInnerProductSpace

variable {n m : ℕ} (s : Setup n m) (lam : ℝ) (X Z : Word (n+m)) (β : ℝ)
  (S : Finset (Fin (n+m))) (w : ℝ)
local notation "γ" => stdGaussian (Space (n+m))
local notation "U" => s.pairInput lam X Z w
local notation "K" => s.directHeat lam w
local notation "V" => s.standardized lam X Z β w
local notation "p" => mix X.p Z.p
local notation "O" => s.oppositeHeat lam w

theorem avgRow_bound {d : ℝ} (hs : s.Speeds lam w d) (ha : ∀ j, 1 ≤ s.a j)
    (hl : S ⊆ lows n m) :
    (∑ i ∈ S, ‖s.avgRow lam Z w i‖^2) ≤ 4*SyncLabel.power s.L Z := by
  rw [← s.low_power_eq Z,mul_sum]
  have hi (i) (hz : i ∈ S) : ‖s.avgRow lam Z w i‖^2 ≤ 4*s.displacementRow Z i :=
    (averaged_bound Z.p (opposite (s.run lam) Z w)
      (fun j => opposite (s.run lam) Z w j i)).trans
        (s.row_upper lam Z w ha (fun i => (hs.heat i).1) i (hl hz))
  exact (sum_le_sum hi).trans (sum_le_sum_of_subset_of_nonneg hl
    fun i _ _ => mul_nonneg (by norm_num) (s.row_nn Z i))

theorem testPair_avg (g : Space (n+m) → ℝ) (hw : w ∈ s.span) (hb : 0 < β)
    (hg : s.testable lam X Z β w g) {M : ℝ} (hM : 0 < M) (hu : ∀ i, K i ≤ M)
    (i : Fin (n+m)) :
    |s.testPair lam X Z β w g (fun _ => s.avgRow lam Z w i)| ≤
      √(M/β) * ‖s.avgRow lam Z w i‖ * ‖s.lifted lam X Z β w g‖ := by
  let f := s.avgRow lam Z w i
  have hf : (∫ z, f z ∂γ) = 0 := averaged_zero Z.p (opposite (s.run lam) Z w)
    (fun j => opposite (s.run lam) Z w j i) (normalized_centered Z O i)
  have he := attenuate_rows p U (s.positive_direct lam hw) hu hb hM f hf g hg
  have hN := s.lifted_norm lam X Z β w g hw hb.le hg
  unfold standardized at hN
  rw [← hN,sqrt_sq (norm_nonneg _)] at he
  rw [s.testPair_integral lam X Z β w g hw hb.le hg _ (fun _ => ⇑f)
    (fun _ => Filter.EventuallyEq.rfl)]
  exact he

theorem innovation_axis (g : Space (n+m) → ℝ) (hw : w ∈ s.span) (hb : 0 < β)
    (hg : s.testable lam X Z β w g) {M d : ℝ} (hM : 0 < M) (hu : ∀ i, K i ≤ M)
    (hs : s.Speeds lam w d) (i : Fin (n+m)) :
    ⟪includeRow X.I Z.I (n+m) (s.innovation lam X Z w i),s.lifted lam X Z β w g⟫ ≤
      (O i * ‖s.lifted lam X Z β w (s.predict lam X Z β w i)‖ +
      6 * √(M/β) * ‖s.avgRow lam Z w i‖) * ‖s.lifted lam X Z β w g‖ :=
  attenuated_point (sqrt_nonneg _) (norm_nonneg _) (norm_nonneg _) (hs.heat i)
    (abs_real_inner_le_norm _ _) (s.testPair_avg lam X Z β w g hw hb hg hM hu i)
    (s.testPair_center lam X Z β w g hw hb.le hg i)

variable {s X Z β S w} {b : Base} {r : Margin b} {ε : ℝ} {a : Accuracy r ε}
    {P δ A M C σ d : ℝ} {I : Set ℝ} {g : ℝ → ℝ}

theorem innovation_chosen (h : s.Bounds a S P β δ A M C I g σ)
    (X Z : Word (n+m)) (hw : w ∈ J) (hs : s.Speeds r.lam w d)
    (hp : (∑ i ∈ S, (s.oppositeHeat r.lam w i)^2 * ∑ j, (mix X.p Z.p).prob j *
      ∫ z, (s.predict r.lam X Z β w i (s.standardized r.lam X Z β w j + z))^2 ∂γ) ≤
      5*δ*(SyncLabel.power s.L Z + highLoss n m Z)) :
    ⟪s.innovation r.lam X Z w,s.original r.lam X Z β S w⟫ ≤
      √(a.δ*(SyncLabel.power s.L Z + highLoss n m Z)/6*(100*s.projectedCost r.lam X Z β S w)) := by
  have hw' := h.inside (h.covers (J_wide hw))
  have he : 0 ≤ SyncLabel.power s.L Z := by
    rw [SyncLabel.power_eq]
    exact sum_nonneg fun i _ => mul_nonneg (Z.p.nonneg i) (sq_nonneg _)
  have hh : 0 ≤ highLoss n m Z := mul_nonneg zero_le_two ENNReal.toReal_nonneg
  let y := fun i => s.lifted r.lam X Z β w (s.predict r.lam X Z β w i)
  let q := fun i => s.lifted r.lam X Z β w (s.testQ r.lam X Z β w i)
  let v := s.innovation r.lam X Z w
  rw [original,pull_inner,chosen,masked_pair]
  refine attenuated_sum S (s.oppositeHeat r.lam w) (fun i => ‖y i‖)
    (fun i => ‖s.avgRow r.lam Z w i‖) (fun i => ‖q i‖)
    (fun i => ⟪includeField X Z v i,q i⟫)
    he hh h.direct_pos h.positive h.probe_pos h.central ?_
    (s.avgRow_bound r.lam Z S w hs (fun j => le_trans (by norm_num) (h.large j)) h.low)
    (s.original_norm r.lam X Z β S w hw' h.positive.le hs) ?_
  · refine Eq.trans_le (sum_congr rfl fun i _ => ?_) hp
    exact congrArg ((s.oppositeHeat r.lam w i)^2 * ·)
      (s.lifted_norm r.lam X Z β w _ hw' h.positive.le (s.predict_lp r.lam X Z β w i))
  · intro i _
    exact s.innovation_axis r.lam X Z β w _ hw' h.positive (s.testQ_lp r.lam X Z β w i)
      h.upper_strict (h.heat w hw) hs i

end Six.SyncJoin.Setup
