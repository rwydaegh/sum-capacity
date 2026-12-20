import Six.SyncJoinBounds
import Six.SyncJoinRotate
import Six.SyncJoinAssembly
import Six.SyncJoinWindow

/-! The estimates still needed on the residual path. All four scalar
costs in the profile and both estimation errors are measured from the
actual finite words. The opposite word is expressed in a basis that
diagonalizes its high covariance. -/

noncomputable section
namespace Six.SyncJoin.Setup
open MeasureTheory ProbabilityTheory Letters Letters.Channel Real Sync SyncGradient
  SyncComplement SyncSeparation Finset Filter

variable {n m : ℕ} (s : Setup n m) {b : Base} {r : Margin b}
  {ε : ℝ} (a : Accuracy r ε) (hs : ∀ i, AxisBound r (s.L i))
  (X Z : Word (n+m))

def principal (n m : ℕ) (Z : Word (n+m)) := rotate (rotation n m Z) Z

def highLoss (n m : ℕ) (Z : Word (n+m)) := marginal Z.p.dist (sndMap n m ∘ Z.X) 1 1.6

local notation "V" => principal n m Z

theorem principal_loss : highLoss n m V = highLoss n m Z := by
  have he : sndMap n m ∘ (V).X = rotation n m Z ∘ (sndMap n m ∘ Z.X) :=
    funext fun a => rotate_high (rotation n m Z) Z a
  rw [highLoss, he]
  exact marginal_rotate _ (μ := Z.p.dist) (measurable_of_finite _) _ _

theorem principal_diag : ∀ i ∈ highs n m, ∀ j ∈ highs n m, j ≠ i →
    C (axes (n+m)) (V).p (V).X i j = 0 := by
  intro i hi j hj hne
  obtain ⟨i,_,rfl⟩ := mem_map.mp hi
  obtain ⟨j,_,rfl⟩ := mem_map.mp hj
  exact diagonalized Z i j (fun h => hne (by subst j; rfl))

theorem label_marginal {α : Type} [Fintype α] (l : Label.Split Z.p α) :
    highLoss n m (SyncLabel.residual s.L Z l) = highLoss n m Z := by
  classical
  let R := SyncLabel.residual s.L Z l
  let I : R.I → Z.I := fun ai => ai.2
  have hi : MeasurePreserving I R.p.dist Z.p.dist := by
    refine ⟨measurable_of_finite _, Measure.ext_of_singleton fun j => ?_⟩
    have hm := measurable_of_finite I
    have hs := measurableSet_singleton j
    have hf : Measurable (Set.indicator {j} (1 : Z.I → ℝ)) := measurable_const.indicator hs
    apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
    change (R.p.dist.map I).real {j} = Z.p.dist.real {j}
    rw [← integral_indicator_one hs, ← integral_indicator_one hs,
      integral_map hm.aemeasurable hf.aestronglyMeasurable,
      Entropy.Law.integral_dist, Entropy.Law.integral_dist]
    exact SyncLabel.joint_word_sum Z l (Set.indicator {j} (1 : Z.I → ℝ))
  have he : sndMap n m ∘ R.X = (sndMap n m ∘ Z.X) ∘ I := s.residual_high Z l
  change marginal R.p.dist (sndMap n m ∘ R.X) _ _ = _
  rw [he]
  exact marginal_comp hi (measurable_of_finite _)

structure Portion where
  L : ℝ
  σ : ℝ
  hL : 0 ≤ L
  cap : L ≤ (s.path hs X Z).loss

def stats (p : s.Portion hs X Z) : SyncComplement.Split where
  E := SyncLabel.power s.L Z
  W := highLoss n m Z
  U := s.wordCov Z
  A := (s.path hs X Z).signed
  η := s.variance r.lam V
  σ := p.σ
  L₀ := (s.path hs X Z).loss-p.L
  L₁ := p.L
  hE := by
    rw [SyncLabel.power_eq]
    exact sum_nonneg fun i _ => mul_nonneg (Z.p.nonneg i) (sq_nonneg _)
  hW := mul_nonneg zero_le_two ENNReal.toReal_nonneg
  hU := s.wordCov_nn Z
  hη := s.variance_nn _ _
  h₀ := sub_nonneg.mpr p.cap
  h₁ := p.hL

variable {P H : ℝ} {c : Band} (p : s.Portion hs X Z)
local notation "d₁" => s.stats hs X Z p

/-- Only the separation and projection estimates are used as
analytical inputs. No joint entropy bound is assumed. -/
structure Separate (c : Band) (P H : ℝ) where
  R : ℝ
  B : ℝ
  I : ℝ
  hR : 1 ≤ R
  hB : 0 ≤ B
  capB : B^2 + 2*B ≤ b.B
  capR : jointFactor R ≤ b.J
  fastRate : c.fastRate ≤ R
  lowRate : c.lowRate ≤ R
  speed : 4*b.F*p.σ^2 ≤ 1
  mismatch : (∫ w in J, gap (s.risk r.lam X) (s.quick r.lam V) w) ≤ R*((d₁).M + (d₁).U + (d₁).η)
  signed : |(d₁).A| ≤ R*((∫ w in central, s.risk r.lam X w) + ((d₁).M + (d₁).U + (d₁).η))
  variance : (d₁).η ≤ B*(√((d₁).η*(d₁).M) + √(a.δ*((d₁).E+(d₁).W)*p.L))
  gain : (1-a.δ')*H/P*I - a.δ'*((d₁).E+(d₁).W) ≤ p.L
  window : 1-ε/4 ≤ I

theorem projection (h : s.Range r.lam c) (g : Geometry (n := n) (m := m) V c)
    (e : s.Separate a hs X Z p c P H) :
    Nonempty (s.Projection a hs X Z P H (highLoss n m Z)) := by
  have hR : 0 ≤ e.R := zero_le_one.trans e.hR
  have h₁ : s.wordCov V = (d₁).U := s.rotated_cov (rotation n m Z) Z
  have h₂ : SyncLabel.power s.L V = (d₁).E := s.rotated_power (rotation n m Z) Z
  have h₃ : s.variance r.lam V = (d₁).η := rfl
  have hc : 0 ≤ (d₁).U + (d₁).η := add_nonneg (d₁).hU (d₁).hη
  have hm : (d₁).U + (d₁).η ≤ ((d₁).M + (d₁).U + (d₁).η) := add_le_add (le_add_of_nonneg_left (d₁).M_nn) le_rfl
  have profiles : Profiles d₁ e.R := by
    refine ⟨s.quick r.lam V,s.risk r.lam X,hR,fun w _ => s.quick_nn _ _ w,
      s.risk_nn _ _,s.gap_int r.lam X V h.early r.hlam.le h.acceleration,e.mismatch,
      ?_,s.risk_decay r.lam X h.early r.hlam.le h.acceleration,?_,?_,e.signed⟩
    · intro u hu v hv huv
      have hh := fast_bound h g u hu v hv huv
      rw [h₁,h₃] at hh
      exact hh.trans (add_le_add le_rfl (mul_le_mul e.fastRate hm hc hR))
    · have hh := low_bound h g
      rw [h₁,h₂,h₃] at hh
      exact hh.trans (mul_le_mul_of_nonneg_right e.lowRate hc)
    · have hh := s.marginal_bound r.lam V
      have hw : (d₁).W = highLoss n m V := (principal_loss Z).symm
      rw [hw]
      refine hh.trans ?_
      linarith only [s.quick_nn r.lam V 0, mul_le_mul_of_nonneg_right e.hR (s.quick_nn r.lam V 0)]
  refine ⟨⟨d₁,e.I,of_profiles profiles e.hB e.capB e.capR e.speed e.variance,
    rfl,?_,rfl,rfl,rfl,e.gain,e.window⟩⟩
  exact (sub_add_cancel _ _).symm

end Six.SyncJoin.Setup
