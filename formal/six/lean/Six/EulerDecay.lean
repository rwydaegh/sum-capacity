import Six.EulerHeat
import Six.FarReplace

/-! Averaging the one-class score comparison over an actual finite split. -/
noncomputable section
namespace Six.Euler
open Set Six.Label

variable {n : ℕ} {q z t r s g δ L : ℝ} {α β : Type} [Fintype α] [Fintype β]

theorem condD_nonneg (u : Word n) (p : Split u.p α) (hq : 0 ≤ q) (ht : 0 < t) :
    0 ≤ u.condD p t q :=
  Finset.sum_nonneg fun i _ =>
    mul_nonneg (p.weight.nonneg i) ((u.fiber p i).D_nonneg ht (by positivity))

theorem pairD_nonneg (u v : Word n) (p : Split u.p α) (p' : Split v.p β)
    (a : ℝ) (hg : 0 < g) (hq : 0 ≤ q) : 0 ≤ u.pairD v p p' a g q :=
  Finset.sum_nonneg fun i _ => mul_nonneg (p.weight.nonneg i)
    (Finset.sum_nonneg fun j _ => mul_nonneg (p'.weight.nonneg j)
      (Word.D_nonneg _ hg (by positivity)))

theorem condD_anti (u : Word n) (p : Split u.p α) (hq : 0 ≤ q)
    (ht : 0 < t) (hts : t ≤ s) : u.condD p s q ≤ u.condD p t q := by
  refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (p.weight.nonneg i)
  rw [add_comm s q, add_comm t q]
  have hs : 0 < s := ht.trans_le hts
  apply (mul_le_mul_iff_right₀ (show 0 < q+t by positivity)).mp
  exact (mul_le_mul_of_nonneg_right (add_le_add_right hts q)
    ((u.fiber p i).D_nonneg hs (by positivity))).trans
      ((u.fiber p i).D_contraction hq ht hts)

def Sharp (u : Word n) (q : ℝ) : Prop :=
  ∀ s : ℝ, 0 < s → s ≤ 1 →
    (1+q)^2 * Heat.J u.p u.X 1 (q+1) / ((q+s)^2*(1-(1-s)/4)) ≤
      Heat.J u.p u.X s (q+s)

theorem early_word (u : Word n) (hq : 0 < q) (hq1 : q ≤ 1)
    (hz : 0 < z) (hzq : z ≤ q/60) (hj : Sharp u q) :
    (1+33/(32*q))*u.D 1 (1+q) ≤ u.D z (z+q) := by
  rw [add_comm (1:ℝ) q, add_comm z q, u.D_eq_heat, u.D_eq_heat]
  refine early (D := fun s => Heat.D u.p u.X s (q+s))
    (J := fun s => Heat.J u.p u.X s (q+s)) hq hq1 hz hzq ?_ ?_ ?_ ?_
  · simpa only [Word.D_eq_heat] using u.D_nonneg one_pos (by positivity : 0 < q+1)
  · rw [add_comm (1:ℝ) q]
    exact Heat.D_le_mul_J u.p u.X one_pos (by positivity)
  · intro s hs
    have hs' := hz.trans_le hs.1
    exact Heat.D_derivative u.p u.X hs' (by positivity)
  · exact fun s hs => hj s (hz.trans_le hs.1) hs.2

theorem early_split (u : Word n) (p : Split u.p α)
    (hq : 0 < q) (hq1 : q ≤ 1) (hz : 0 < z) (hzq : z ≤ q/60)
    (hj : ∀ i, Sharp (u.fiber p i) q) :
    (1+33/(32*q))*u.condD p 1 q ≤ u.condD p z q := by
  unfold Word.condD
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (early_word _ hq hq1 hz hzq (hj i)) (p.weight.nonneg i)

end Six.Euler
