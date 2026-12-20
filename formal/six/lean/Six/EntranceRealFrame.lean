import Six.EntranceRealKept

/-! The two kept-output bounds in the actual direct frames.
The matched basis belongs to the other sender in each case.
Consequently the primed direct power and the unprimed interfering
power appear in the same kept cross entropy. -/

noncomputable section
namespace Six.EntranceReal.Kept

open Letters.Channel Real FrameCov Frames Comparison Comparison.TwoRows
  PhasePrice FrameBridge FrameOutput Finset

variable {n : ℕ} (x y : Word n) (k : Constants) (v : Reference)
    (d : Planes.Decomposition (low x v.g) (low y v.g))
    {δ : ℝ} (hv : Valid v δ) (a₁ a₂ : ℝ) (i j : Row)

private theorem part (w : ℝ) (X Y : d.Index → ℝ) (p q : Bool) (R U V : ℝ)
    (hp : 0 < R) (he : R = U + v.g * (1+V)) :
    (∑ l, if tag d w l = (p,q) then term v.g R (X l) (Y l) 0 else 0) =
      (Frames.count d w p q : ℝ) * log R +
      ((blockPower x y d w X p q - Frames.count d w p q * U) +
        v.g * (blockPower x y d w Y p q - Frames.count d w p q * V))/R := by
  let N := (Frames.count d w p q : ℝ)
  let A := blockPower x y d w X p q
  let B := blockPower x y d w Y p q
  have hh : (∑ l, if tag d w l = (p,q) then term v.g R (X l) (Y l) 0 else 0) =
      N * log R + (A+v.g*B+N*v.g)/R - N := by
    unfold A B N Frames.count blockPower
    rw [Nat.cast_sum,sum_mul,sum_mul,mul_sum,← sum_add_distrib,← sum_add_distrib,
      sum_div,← sum_add_distrib,← sum_sub_distrib]
    refine sum_congr rfl fun l _ => ?_
    by_cases h : tag d w l = (p,q) <;> simp [h,term]
  rw [hh,add_sub_assoc,div_sub' hp.ne']
  congr 2
  unfold A B N
  rw [he]
  ring

local notation "w" => width k v.g
local notation "r" => measured₁ x y k v d a₁ i
local notation "s" => measured₂ x y k v d a₂ j
local notation "f" => common x y k v d
local notation "e₂" => OrthonormalBasis.reindex (Frames.second d) (Equiv.symm (matching d w))
local notation "e₁" => first d w
local notation "z₂" => (fun l => Prod.swap (tag d w l))

include hv in
theorem cross₁ : cross x y e₂ (tag d w) v 0 = kept v f r s := by
  rw [kept,(moments₁ x y k v d a₁ i).1]
  unfold cross
  have hm (l : d.Index) : matching d w l = partner d w l := rfl
  simp only [OrthonormalBasis.reindex_apply,Equiv.symm_symm,hm]
  rw [part x y v d w _ _ true false (K0 v.g v.s v.t) (P0 v.g v.s) v.t (reference_pos v hv true false) rfl,
    part x y v d w _ _ false false (KL v.g v.p) v.p v.p (reference_pos v hv false false) rfl]
  have hc := (common_power x y d w false).1
  unfold direct₁ at hc
  rw [hc]
  simp only [measured₁,measured₂,FrameReadings.row₁,FrameReadings.row₂,FrameReadings.receiver,
    common,FrameReadings.frame,k₀,n₁,power₂,direct₁]
  ring

include hv in
theorem cross₂ : cross y x e₁ z₂ v 0 = kept v f s r := by
  rw [kept,(moments₂ x y k v d a₂ j).1]
  unfold cross
  have hs (l : d.Index) (a b : Bool) :
      (tag d w l).swap = (a,b) ↔ tag d w l = (b,a) := by
    cases tag d w l
    simp [and_comm]
  simp only [hs]
  rw [part x y v d w _ _ false true (K0 v.g v.s v.t) (P0 v.g v.s) v.t (reference_pos v hv true false) rfl,
    part x y v d w _ _ false false (KL v.g v.p) v.p v.p (reference_pos v hv false false) rfl]
  have hc := (common_power x y d w false).2
  unfold direct₂ at hc
  rw [hc]
  simp only [measured₁,measured₂,FrameReadings.row₁,FrameReadings.row₂,FrameReadings.receiver,
    common,FrameReadings.frame,k₀,n₂,power₁,direct₂]
  ring

include hv in
theorem start₁ (ha : a₁^2 = v.g) :
    (r).Y ≤ kept v f r s + psi x y e₂ (tag d w) k v a₁ := by
  rw [← cross₁ x y k v d hv a₁ a₂ i j]
  exact start x y _ _ k v hv ha

include hv in
theorem start₂ (ha : a₂^2 = v.g) :
    (s).Y ≤ kept v f s r + psi y x e₁ z₂ k v a₂ := by
  rw [← cross₂ x y k v d hv a₁ a₂ i j]
  exact start y x _ _ k v hv ha

end Six.EntranceReal.Kept
