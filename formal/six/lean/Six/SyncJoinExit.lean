import Six.SyncJoinEntry
import Six.SyncJoinConditional

/-! Exact terminal entropy of the finite path. -/

noncomputable section
namespace Six.SyncJoin.Setup
open MeasureTheory ProbabilityTheory Letters Letters.Channel Letters.Entropy
  Real Sync Finset

variable {n m : ℕ} (s : Setup n m) (X : Word (n+m)) (lam : ℝ)

def kStar (lam : ℝ) := (s.q + s.d)*exp (-s.q/(s.q+s.d)+lam)

theorem kStar_pos : 0 < s.kStar lam :=
  mul_pos (add_pos (s.hd.trans_le s.hdq) s.hd) (exp_pos _)

def left (X : Word (n+m)) (i : X.I) : Space n := (unstack n m (X.X i)).1

def right (X : Word (n+m)) (i : X.I) : Space m := (unstack n m (X.X i)).2

theorem terminal_reading :
    normalized X (fun k => (full s.hd s.hdq lam s.L k).T) =
      join (units (fun _ => s.T) (left (n := n) (m := m) X))
        (units (fun _ => s.kStar lam) (right (n := n) (m := m) X)) := by
  funext u
  apply stack_ext
  · intro i
    rw [join, stack_left, units_apply]
    change invStd (full s.hd s.hdq lam s.L (Fin.castAdd m i)).T * X.X u (Fin.castAdd m i) = _
    rw [full, L, cat_left]
    change invStd s.T * X.X u (Fin.castAdd m i) = _
    rw [invStd_eq ((s.ht i).trans (s.htT i))]
    rfl
  · intro i
    rw [join, stack_right, units_apply]
    change invStd (full s.hd s.hdq lam s.L (Fin.natAdd n i)).T * X.X u (Fin.natAdd n i) = _
    rw [full, L, cat_right]
    change invStd (s.kStar lam) * X.X u (Fin.natAdd n i) = _
    rw [invStd_eq (s.kStar_pos lam)]
    rfl

theorem ending :
    endingEntropy s.hd s.hdq lam s.L X =
      exitValue X.p.dist (left (n := n) (m := m) X)
        (right (n := n) (m := m) X) s.P (fun _ => s.T) (s.kStar lam) := by
  rw [endingEntropy, terminalEntropy, terminal_reading, exitValue, finite_H, Fin.sum_univ_add]
  have hl (i : Fin n) : Axis.finish (energy X.p X.X (Fin.castAdd m i))
      (s.L (Fin.castAdd m i)) =
        -reference (s.P i) s.T (moment X.p.dist (left (n := n) (m := m) X) i) := by
    have hm : moment X.p.dist (left (n := n) (m := m) X) i =
        energy X.p X.X (Fin.castAdd m i) := by
      rw [moment, Law.integral_dist]
      rfl
    rw [hm, L, cat_left, Axis.finish, reference]
    ring
  simp_rw [hl]
  simp only [L, cat_right, Axis.finish, sum_const_zero, add_zero, sum_neg_distrib, sub_eq_add_neg]

end Six.SyncJoin.Setup
