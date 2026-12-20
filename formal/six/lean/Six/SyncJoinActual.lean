import Six.SyncJoinConditioning
import Six.SyncJoinCovariation
import Six.SyncJoinPosterior

/-! The two increments of posterior variance are computed on the
same noise realization. The effect of accelerating the high block
and the interaction derivative are therefore identities for these
particular vectors, including zero-probability input letters. -/

noncomputable section
namespace Six.SyncJoin
open MeasureTheory ProbabilityTheory Letters Letters.Channel Letters.Entropy
  Letters.InformationDerivative Letters.ShiftLaw MMSE Real Finset Sync SyncGradient
open scoped RealInnerProductSpace

section Direct

variable {k : ℕ} (X : Word k) (u : Fin k → ℝ)

theorem normalized_risk (hu : ∀ i, 0 < u i) (i : Fin k) :
    MMSE.risk X.p (normalized X u) (fun a => normalized X u a i) = separateRisk X u i := by
  let f := fun a => X.X a i
  let v := normalized X u
  change momentCov X.p v (fun a => invStd (u i)*f a) (fun a => invStd (u i)*f a) = _
  rw [moment_smul,moment_symm,moment_smul,← mul_assoc,← sq,invStd_sq (hu i)]
  unfold separateRisk MMSE.M
  rw [centers_normalized X u hu,div_eq_inv_mul]
  simp only [axes,EuclideanSpace.basisFun_inner]
  rfl

variable {A B : ℝ} (C : Fin k → Clock A B) (Z : Word k) (w : ℝ)

def dx : Field X Z := Block.rows fun i =>
  differenceX X.p Z.p (direct C X w) (opposite C Z w) (fun a => direct C X w a i)

def dz : Field X Z := Block.rows fun i =>
  differenceZ X.p Z.p (direct C X w) (opposite C Z w) (fun b => opposite C Z w b i)

theorem dx_norm (hw : w ∈ Set.Icc A B) (i) :
    ‖dx X C Z w i‖^2 = firstExcess C X Z w i := by
  have he := differenceX_sq X.p Z.p (direct C X w) (opposite C Z w) (fun a => direct C X w a i)
  unfold direct at he
  rw [normalized_risk X _ (fun j => (C j).k_pos w hw)] at he
  exact he

theorem dz_norm (hw : w ∈ Set.Icc A B) (i) :
    ‖dz X C Z w i‖^2 = secondExcess C X Z w i := by
  have he := differenceZ_sq X.p Z.p (direct C X w) (opposite C Z w) (fun a => opposite C Z w a i)
  unfold opposite at he
  rw [normalized_risk Z _ (fun j => (C j).s_pos w hw)] at he
  exact he

theorem low_mixed (i : Fin k) :
    (mixedGap X.p Z.p (direct C X w) (opposite C Z w) i)^2 ≤
      ‖dx X C Z w i‖^2 * Sync.energy Z.p (opposite C Z w) i := by
  rw [mixedGap,neg_sq]
  exact signed_cauchy X.p Z.p (direct C X w) (opposite C Z w)
    (fun a => direct C X w a i) (fun a => opposite C Z w a i)

end Direct

namespace Setup
variable {n m : ℕ} (s : Setup n m) (lam : ℝ) (X Z : Word (n+m)) (w : ℝ)

def gRow (i : Fin (n+m)) :=
  mixedGap X.p Z.p (direct (s.run lam) X w) (opposite (s.run lam) Z w) i

theorem turn_eq :
    s.turn X Z lam w = ∑ i ∈ highs n m, (mixedFirst X.p Z.p
      (direct (s.run lam) X w) (opposite (s.run lam) Z w) i - s.gRow lam X Z w i) := by
  have he : s.turn X Z lam w =
      perturb X.p Z.p (direct (s.run lam) X w) (opposite (s.run lam) Z w)
        (fun i => highMask (s.L i)) := by
    simp only [turn,run,direct,opposite,clocks,FullClock.same_k,FullClock.same_s]
  rw [he,perturb_sum,Fin.sum_univ_add,high_sum]
  simp only [L,cat_left,cat_right,highMask,zero_mul,one_mul,sum_const_zero,zero_add,gRow]

theorem risk_eq :
    s.risk lam X w = ∑ i ∈ highs n m, separateRisk X (s.directHeat lam w) i := by
  rw [risk,slow,Finset.sum_div]
  refine sum_congr rfl fun i hi => ?_
  have he : s.directHeat lam w i = highNoise s.d (s.d/s.q) (fun v => lam*bump v) w := by
    obtain ⟨j,_,rfl⟩ := mem_map.mp hi
    change s.directHeat lam w (Fin.natAdd n j) = _
    rw [directHeat,run, full, L, cat_right]
    rfl
  rw [separateRisk,he]

theorem turn_difference (h : s.early) (hw : w ∈ wide) :
    s.turn X Z lam w - s.risk lam X w =
      (∑ i ∈ highs n m, ‖dx X (s.run lam) Z w i‖^2) - ∑ i ∈ highs n m, s.gRow lam X Z w i := by
  rw [turn_eq,risk_eq,← sum_sub_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [dx_norm X _ Z _ (Set.Ioo_subset_Icc_self (s.inside_wide h hw)),firstExcess]
  exact sub_right_comm _ _ _

theorem interaction_eq (h : s.early) (hw : w ∈ wide) :
    interactionRate X Z (s.run lam) w =
      ∑ i, ((SyncJoin.speed (s.run lam i) w + s.rates lam w i)*s.gRow lam X Z w i -
        SyncJoin.speed (s.run lam i) w * ‖dx X (s.run lam) Z w i‖^2 -
        s.rates lam w i * ‖dz X (s.run lam) Z w i‖^2) := by
  have hu := s.inside_wide h hw
  simp_rw [dx_norm X (s.run lam) Z w (Set.Ioo_subset_Icc_self hu),
    dz_norm X (s.run lam) Z w (Set.Ioo_subset_Icc_self hu)]
  exact interaction_identity (s.run lam) X Z hu

theorem row_upper (hz : ∀ i, 1 ≤ s.a i)
    (ht : ∀ i, 1/4 ≤ s.oppositeHeat lam w i) (i : Fin (n+m)) (hi : i ∈ lows n m) :
    Sync.energy Z.p (opposite (s.run lam) Z w) i ≤ 4*s.displacementRow Z i := by
  have hp : 0 < s.oppositeHeat lam w i := lt_of_lt_of_le (by norm_num) (ht i)
  have he : 1 ≤ s.weight i := by
    obtain ⟨j,_,rfl⟩ := mem_map.mp hi
    change 1 ≤ s.weight (Fin.castAdd m j)
    rw [weight,cat_left]
    exact hz j
  have hu : C (axes (n+m)) Z.p Z.X i i = Sync.energy Z.p Z.X i := by
    simp only [C_diag,HeatBlocks.energy,axes,EuclideanSpace.basisFun_inner,Sync.energy]
  have hn : 0 ≤ Sync.energy Z.p Z.X i := hu ▸ C_nonneg (axes (n+m)) Z.p Z.X i
  change Sync.energy Z.p (normalized Z (s.oppositeHeat lam w)) i ≤ _
  rw [energy_normalized Z _ i hp,displacementRow,hu]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hn he) (by norm_num))
  rw [div_le_iff₀ hp]
  linarith only [mul_le_mul_of_nonneg_left (ht i) hn]

theorem signed_correlation (hz : ∀ i, 1 ≤ s.a i)
    (ht : ∀ i, 1/4 ≤ s.oppositeHeat lam w i) (i : Fin (n+m)) (hi : i ∈ lows n m) :
    (s.gRow lam X Z w i)^2 ≤ 4*‖dx X (s.run lam) Z w i‖^2*s.displacementRow Z i := by
  refine (low_mixed X (s.run lam) Z w i).trans ?_
  linarith only [mul_le_mul_of_nonneg_left (s.row_upper lam Z w hz ht i hi)
    (sq_nonneg ‖dx X (s.run lam) Z w i‖)]

end Setup
end Six.SyncJoin
