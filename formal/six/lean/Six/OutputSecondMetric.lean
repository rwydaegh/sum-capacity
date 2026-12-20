import Six.FineRotation
import Six.OutputErrorDirect

/-! The primed high direction has conditional noise scale α. The dual
test in the opposite block uses the reciprocal scale. The two factors
cancel in their cross moment. -/

noncomputable section
namespace Six.OutputSecond
open Letters.Channel MeasureTheory ProbabilityTheory InformationTheory Real WithLp
  FineRotation
open scoped ENNReal RealInnerProductSpace

variable {b h r m : ℕ} {ι : Type} [Fintype ι]
    (J : Space r × Space m ≃ᵐ Space b × Space h)
    (e : OrthonormalBasis ι ℝ (Space m)) (c : ι → ℝ) (α : ℝ)

local notation "V" => Space r × Space m
local notation "D" => Space b × Space h
local notation "L" => diag e c

def dualTest (u : Space m) : D :=
  (α⁻¹ • (J (0,L u)).1,(J (0,L u)).2)

def test (v : V) : D := (α • (J v).1,(J v).2)

def resTest (v : WithLp 2 V) : D :=
  test J α v.ofLp - dualTest J e c α (L v.ofLp.2)

def separate (z : D) : Space m := L (J.symm (α⁻¹ • z.1,z.2)).2

def centeredPair (z : D) : V := J.symm (α • z.1,z.2)

def leftover (z : D) : WithLp 2 V :=
  toLp 2 (centeredPair J α z - (0,L (separate J e c α z)))

local notation "P" => dualTest J e c α
local notation "Q" => test J α
local notation "H" => resTest J e c α
local notation "G" => separate J e c α
local notation "R" => leftover J e c α

variable (ha : α ≠ 0)
    (hadd : ∀ p q, J (p+q) = J p + J q)
    (hn : ∀ p, ‖(J p).1‖^2 + ‖(J p).2‖^2 = ‖p.1‖^2 + ‖p.2‖^2)
    (hp : ∀ u, ‖(dualTest J e c α u).1‖^2 + ‖(dualTest J e c α u).2‖^2 = ‖u‖^2)

include hadd hn in
theorem pair_inner (z u : V) :
    ⟪(J z).1,(J u).1⟫ + ⟪(J z).2,(J u).2⟫ = ⟪z.1,u.1⟫ + ⟪z.2,u.2⟫ := by
  have he := hn (z+u)
  simp only [hadd,Prod.fst_add,Prod.snd_add,norm_add_sq_real] at he
  linarith only [hn z,hn u,he]

include hadd hn in
theorem pair_inverse (z : D) (u : V) :
    ⟪(J.symm z).1,u.1⟫ + ⟪(J.symm z).2,u.2⟫ = ⟪z.1,(J u).1⟫ + ⟪z.2,(J u).2⟫ := by
  have he := pair_inner J hadd hn (J.symm z) u
  rw [MeasurableEquiv.apply_symm_apply] at he
  exact he.symm

include hadd hn in
theorem dual_inner (z : D) (u : Space m) :
    ⟪(G) z,u⟫ = ⟪z.1,((P) u).1⟫ + ⟪z.2,((P) u).2⟫ := by
  have he := pair_inverse J hadd hn (α⁻¹ • z.1,z.2) (0,L u)
  simp only [inner_zero_right,zero_add,real_inner_smul_left] at he
  rw [separate,diag_symm,he,dualTest,real_inner_smul_right]

include hadd hn in
theorem test_inner (z : D) (v : V) :
    ⟪(centeredPair J α z).1,v.1⟫ + ⟪(centeredPair J α z).2,v.2⟫ =
      ⟪z.1,((Q) v).1⟫ + ⟪z.2,((Q) v).2⟫ := by
  rw [centeredPair,pair_inverse J hadd hn]
  simp only [test,real_inner_smul_left,real_inner_smul_right]

include hadd hn in
theorem leftover_inner (z : D) (v : WithLp 2 V) :
    ⟪(R) z,v⟫ = ⟪z.1,((H) v).1⟫ + ⟪z.2,((H) v).2⟫ := by
  simp only [leftover,prod_inner_apply,Prod.fst_sub,Prod.snd_sub,sub_zero,
    inner_sub_left,diag_symm,dual_inner J e c α hadd hn,resTest,inner_sub_right]
  linarith only [test_inner J α hadd hn z v.ofLp]

include hadd hp in
private theorem dual_orthonormal (u v : Space m) :
    ⟪((P) u).1,((P) v).1⟫ + ⟪((P) u).2,((P) v).2⟫ = ⟪u,v⟫ := by
  have hadd' : (P) (u+v) = (P) u + (P) v := by
    have hu : (0,L (u+v)) = ((0,L u) + (0,L v) : V) := by
      rw [Prod.mk_add_mk,zero_add,map_add]
    unfold dualTest
    rw [hu,hadd,Prod.fst_add,Prod.snd_add,smul_add,Prod.mk_add_mk]
  have he := hp (u+v)
  simp only [hadd',Prod.fst_add,Prod.snd_add,norm_add_sq_real] at he
  linarith only [hp u,hp v,he]

include ha hadd hn hp in
theorem dual_orthogonal (u : Space m) (v : WithLp 2 V) :
    ⟪((P) u).1,((H) v).1⟫ + ⟪((P) u).2,((H) v).2⟫ = 0 := by
  have he : ⟪((P) u).1,((Q) v.ofLp).1⟫ + ⟪((P) u).2,((Q) v.ofLp).2⟫ =
      ⟪u,L v.ofLp.2⟫ := by
    have hh := pair_inner J hadd hn (0,L u) v.ofLp
    simp only [inner_zero_left,zero_add,diag_symm] at hh
    simp only [dualTest,test,real_inner_smul_left,real_inner_smul_right,
      mul_inv_cancel_left₀ ha]
    exact hh
  simp only [resTest,Prod.fst_sub,Prod.snd_sub,inner_sub_right]
  linarith only [he,dual_orthonormal J e c α hadd hp u (L v.ofLp.2)]

end Six.OutputSecond
