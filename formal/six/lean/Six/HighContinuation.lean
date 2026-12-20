import Six.HighCover
import Six.HighExtend

/-! # A common variance for the continuation step, even with no high coordinates -/

noncomputable section
namespace Six.SyncJoin.Setup.Schedule.Cover

open Real Sync Set Filter SyncComplement

variable {B R : ℝ} {C : Calibration B R} {u : Schedule C}
  {n m : ℕ} {s : Setup n m} (h : u.Cover s) (q : u.Price)
local notation "l" => C.margin.lam
local notation "M" => ceiling l
local notation "D" => M / lowerHeat u.r

include h in
theorem continuation (w : ℝ) (hw : w ∈ patch u.r) :
    ∃ z : ℝ,
      let K := s.directHeat l w
      let O := s.oppositeHeat l w
      let V := cat (fun _ : Fin n => (0:ℝ)) (fun _ : Fin m => z^2)
      0 ≤ z ∧
      (∀ i : Fin m, K (Fin.natAdd n i) / O (Fin.natAdd n i) = z^2) ∧
      (∀ i : Fin n, K (Fin.castAdd m i)/O (Fin.castAdd m i) ≤ 3*D*s.a i) ∧
      2.6*z^2 ≤ 3*D ∧
      (∀ i, 1.6*V i ≤ K i + q.β) ∧
      (∀ i, K i + q.β + V i + 1 ≤ 3*q.β) := by
  let H := highNoise s.d (s.d/s.q) (fun u => l*bump u) w
  have hh : 0 < H := exp_pos _
  let z := √(H/exp w)
  have he : z^2 = H/exp w := sq_sqrt (div_pos hh (exp_pos w)).le
  have hp : 0 < lowerHeat u.r := by unfold lowerHeat; positivity
  have hm : 0 < M := by unfold ceiling; positivity
  have hd : 0 < D := div_pos hm hp
  have hz : z^2 ≤ D := by
    rw [he]
    exact div_le_div₀ hm.le (h.high w) hp
      ((half_le_self (exp_pos (-u.r)).le).trans (exp_le_exp.mpr hw.1))
  have hk (i) := s.positive_direct l (h.inside hw) i
  let V := cat (fun _ : Fin n => (0:ℝ)) (fun _ : Fin m => z^2)
  have hv (i) : V i ≤ D := by
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · unfold V
      rw [cat_left]
      exact hd.le
    · unfold V
      rw [cat_right]
      exact hz
  refine ⟨z,sqrt_nonneg _,?_,?_,?_,?_,?_⟩
  · intro i
    rw [directHeat,oppositeHeat,run,full,L,cat_right]
    exact he.symm
  · intro i
    have hu := div_le_div₀ hm.le (h.direct w hw (Fin.castAdd m i)) hp
      (h.opposite w hw (Fin.castAdd m i))
    refine hu.trans ?_
    have hf := mul_le_mul_of_nonneg_left (h.toFits.floor i) hd.le
    linarith only [hf,hd]
  · linarith only [hz,hd]
  · intro i
    change 1.6*V i ≤ _
    have hβ : 2*D ≤ q.β := q.noisy
    linarith only [hβ,hv i,hk i,hd]
  · intro i
    change s.directHeat l w i + q.β + V i + 1 ≤ 3*q.β
    have hβ : M+D+1 ≤ q.β := q.budget
    linarith only [hβ,hv i,h.direct w hw i,q.hβ]

end Six.SyncJoin.Setup.Schedule.Cover
