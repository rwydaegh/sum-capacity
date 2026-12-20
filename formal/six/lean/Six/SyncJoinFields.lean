import Six.SyncJoinErrors
import Six.SyncJoinHilbert
import Six.SyncJoinPairing

/-! All separate observation errors on the coupled finite experiment.
The projected part has zero high coordinates. The two scalar profiles
and integrated innovation variance are exact squared norms. -/

noncomputable section
namespace Six.SyncJoin
open MeasureTheory ProbabilityTheory Letters Letters.Channel Real Sync SyncGradient
  SyncSeparation Finset
open scoped RealInnerProductSpace

abbrev Field {k : ℕ} (X Z : Word k) := Block (Fin k) (Block (X.I × Z.I) (Noise k))

namespace Setup
variable {n m : ℕ} (s : Setup n m) (lam : ℝ) (X Z : Word (n+m))

def firstRows (w : ℝ) : Field X Z :=
  Block.rows fun i => Block.first X.p Z.p
    (firstError X (s.directHeat lam w) i ((s.run lam i).h w))

def secondRows (w : ℝ) : Field X Z :=
  Block.rows fun i => Block.second X.p Z.p (secondError Z (s.oppositeHeat lam w) i)

def innovation (w : ℝ) : Field X Z :=
  Block.rows fun i => Block.fluct X.p Z.p (secondError Z (s.oppositeHeat lam w) i)

def combined (w : ℝ) := s.firstRows lam X Z w + s.secondRows lam X Z w

theorem innovation_pair (w : ℝ) :
    ⟪s.innovation lam X Z w,s.combined lam X Z w⟫ = ‖s.innovation lam X Z w‖^2 :=
  Block.rows_pair X.p Z.p
    (fun i => firstError X (s.directHeat lam w) i ((s.run lam i).h w))
    (fun i => secondError Z (s.oppositeHeat lam w) i)

theorem innovation_norm (w : ℝ) :
    ‖s.innovation lam X Z w‖^2 = ∑ i, η (axes (n+m)) Z.p Z.X (s.oppositeHeat lam w) i := by
  rw [innovation,Block.rows_energy]
  refine sum_congr rfl fun i _ => ?_
  rw [Block.fluct,Block.second_norm]
  exact second_center _ _ _

theorem innovation_total (h : s.early) :
    IntegrableOn (fun w => ‖s.innovation lam X Z w‖^2) J ∧
    (∫ w in J, ‖s.innovation lam X Z w‖^2) = s.variance lam Z := by
  have hi (i : Fin (n+m)) := integrableOn_η (axes (n+m)) Z.p Z.X i
    (show IsCompact J from isCompact_Icc) (s.heat_deriv lam h) (s.heat_pos lam h)
  simp_rw [innovation_norm]
  exact ⟨integrable_finsetSum _ (fun i _ => hi i), integral_finsetSum _ (fun i _ => hi i)⟩

theorem first_high (h : s.early) (w : ℝ) (hw : w ∈ J) :
    (∑ i ∈ highs n m, ‖s.firstRows lam X Z w i‖^2) = s.risk lam X w := by
  rw [risk,slow,Finset.sum_div]
  refine sum_congr rfl fun i hi => ?_
  have hi' := (s.run lam i).k_pos w (Set.Ioo_subset_Icc_self (s.inside h hw))
  have hz : (s.run lam i).h w = 0 ∧ s.directHeat lam w i =
      highNoise s.d (s.d/s.q) (fun v => lam*bump v) w := by
    obtain ⟨j,_,rfl⟩ := mem_map.mp hi
    change (s.run lam (Fin.natAdd n j)).h w = 0 ∧
      s.directHeat lam w (Fin.natAdd n j) = _
    rw [directHeat,run, full, L, cat_right]
    exact ⟨rfl,rfl⟩
  change ‖Block.first X.p Z.p (firstError X (s.directHeat lam w) i ((s.run lam i).h w))‖^2 = _
  rw [hz.1, Block.first_norm, SyncJoin.first_energy X (s.directHeat lam w) i hi',hz.2]

theorem second_high (w : ℝ) :
    (∑ i ∈ highs n m, ‖s.secondRows lam X Z w i‖^2) = s.quick lam Z w := by
  unfold quick fast
  refine sum_congr rfl fun i _ => ?_
  exact (Block.second_norm X.p Z.p _).trans (second_energy Z (s.oppositeHeat lam w) i)

theorem mismatch (h : s.early) (w : ℝ) (hw : w ∈ J) (Q : Field X Z)
    (hq : ∀ i ∈ highs n m, Q i = 0) :
    gap (s.risk lam X) (s.quick lam Z) w ≤ ‖s.combined lam X Z w-Q‖^2 := by
  rw [gap,← s.first_high lam X Z h w hw,← s.second_high lam X Z w]
  exact Block.row_restrict _ _ _ Q hq

theorem innovation_le (h : s.early) (Q P : ℝ → Field X Z) {M D L C : ℝ}
    (hy : IntegrableOn (fun w => ‖s.combined lam X Z w - Q w‖^2) J)
    (hp : IntegrableOn (fun w => ‖P w‖^2) J)
    (hq : IntegrableOn (fun w => ‖Q w‖^2) J)
    (ho : ∀ w ∈ J, ⟪s.innovation lam X Z w,Q w⟫ = ⟪P w,Q w⟫)
    (hC : 0 ≤ C)
    (hs : (∫ w in J, ‖s.combined lam X Z w - Q w‖^2) ≤ C^2*M)
    (hd : (∫ w in J, ‖P w‖^2) ≤ D) (hl : (∫ w in J, ‖Q w‖^2) ≤ C^2*L) :
    s.variance lam Z ≤ C * (√(s.variance lam Z*M) + √(D*L)) := by
  have hu := s.innovation_total lam X Z h
  exact pair_integral hu.1 hy hp hq hu.2 (fun w _ => s.innovation_pair lam X Z w)
    ho hC hs hd hl

end Setup
end Six.SyncJoin
