import Six.FrameMeasured
import Six.FrameLabel
import Six.PilotChain
import Six.HeatBlocksContraction

/-! The reference entropy on the direct pilot uses the actual powers
on the rotated high axes and the unchanged common low axes. -/

noncomputable section
namespace Six.FramePilotRef

open Letters.Channel PilotCharge FrameBridge FrameLabel FrameCov Frames PhasePrice
open Comparison Finset Real
open scoped RealInnerProductSpace Classical

def pilotRef (v : Reference) (f : Frame) (r : Row) :=
  r.n * log (C v.g v.s) + f.k₀ * log (CL v.p) + r.mom.pp / C v.g v.s + r.mom.l / CL v.p

def cost (q p : ℝ) := log (1+q) + (p-q)/(1+q)

variable {n : ℕ} (x : Word n)

theorem pilot_le (F : Design x) (q : Fin F.dimK → ℝ) (hq : ∀ i, 0 ≤ q i) :
    pilotH x F ≤ ∑ i, cost (q i) (∑ z, x.p.prob z * (F.pilot (x.X z) i)^2) := by
  let e := EuclideanSpace.basisFun (Fin F.dimK) ℝ
  have hh : HeatBlocks.H e x.p (unitCenters x F) (fun _ => 1) = pilotH x F := by
    have hc : FineDiagonal.centers e (unitCenters x F) (fun _ => 1) = unitCenters x F := by
      funext i
      simp [FineDiagonal.centers, FineRotation.diag_const]
    rw [HeatBlocks.H, hc, pilotH]
    simp [Space]
  have h := HeatBlocks.D_nonneg e x.p (unitCenters x F) q (fun _ => 1)
    (fun _ => one_pos) (fun i => add_pos_of_nonneg_of_pos (hq i) one_pos)
  rw [HeatBlocks.D, hh] at h
  refine (sub_nonneg.mp h).trans_eq ?_
  refine sum_congr rfl fun i _ => ?_
  have hi := hq i
  simp only [e, HeatBlocks.energy, unitCenters, EuclideanSpace.basisFun_inner, cost]
  rw [add_comm (q i) 1]
  field_simp
  ring

variable {P Q : Space n →ₗ[ℝ] Space n} (d : Planes.Decomposition P Q)
    (w : ℝ) (j : Bool) (v : Reference)

theorem coordinate_bound (q : d.Index → ℝ) (hq : ∀ i, 0 ≤ q i) :
    pilotH x (design d w j x v) ≤
      ∑ i ∈ (parts d w j)ᶜ, cost (q i) (axisPower x (FrameLabel.direct d w j i)) := by
  let S := (parts d w j)ᶜ
  let t (i : Fin (Fintype.card S)) := ((Fintype.equivFin S).symm i).val
  have he (i : Fin (Fintype.card S)) :
      (∑ z, x.p.prob z * ((design d w j x v).pilot (x.X z) i)^2) =
      axisPower x (FrameLabel.direct d w j (t i)) :=
    (axisPower_sum x (FrameLabel.direct d w j (t i))).symm
  refine (pilot_le x (design d w j x v) (q ∘ t) (fun i => hq (t i))).trans_eq ?_
  change (∑ i : Fin (Fintype.card S), cost (q (t i)) (∑ z, x.p.prob z *
    ((design d w j x v).pilot (x.X z) i)^2)) = _
  simp_rw [he]
  rw [← Equiv.sum_comp (Fintype.equivFin S)
    (fun i => cost (q (t i)) (axisPower x (FrameLabel.direct d w j (t i))))]
  simp only [t, Equiv.symm_apply_apply]
  exact S.sum_attach (fun i => cost (q i) (axisPower x (FrameLabel.direct d w j i)))


theorem cost_sum (f : d.Index → ℝ) (a b : Bool) (q : ℝ) :
    (∑ i, if tag d w i = (a,b) then cost q (f i) else 0) =
      (Frames.count d w a b : ℝ)*log (1+q) +
      ((∑ i, if tag d w i = (a,b) then f i else 0) - Frames.count d w a b * q)/(1+q) := by
  let S := univ.filter (fun i => tag d w i = (a,b))
  have he : Frames.count d w a b = S.card := (card_filter _ _).symm
  rw [← sum_filter, ← sum_filter, he]
  simp only [cost, sum_add_distrib, ← sum_div, sum_sub_distrib, sum_const, nsmul_eq_mul, S]

def measuredPower (a b : Bool) :=
  ∑ i, if tag d w i = (a,b) then axisPower x (FrameLabel.direct d w j i) else 0

theorem bound {δ : ℝ} (hv : Valid v δ) :
    pilotH x (design d w j x v) ≤
      (Frames.count d w (!j) j : ℝ) * log (C v.g v.s) +
      (measuredPower x d w j (!j) j - Frames.count d w (!j) j * P0 v.g v.s)/C v.g v.s +
      (k₀ d w * log (CL v.p) + (measuredPower x d w j false false - k₀ d w * v.p)/CL v.p) := by
  have hs : 0 < v.s := by
    linarith only [hv.hδ, (abs_lt.mp hv.near.s_close).1, exp_one_gt_d9]
  let q (i : d.Index) := if tag d w i = (!j,j) then P0 v.g v.s else v.p
  have hq (i) : 0 ≤ q i := ite_nonneg (div_pos hs hv.hg).le hv.hp.le
  refine (coordinate_bound x d w j v q hq).trans_eq ?_
  unfold measuredPower C CL k₀
  rw [← cost_sum d w (fun i => axisPower x (FrameLabel.direct d w j i)) (!j) j,
    ← cost_sum d w (fun i => axisPower x (FrameLabel.direct d w j i)) false false,
    ← sum_add_distrib]
  have he : (parts d w j)ᶜ = univ.filter (fun i => i ∉ parts d w j) := by
    ext i
    simp
  rw [he, sum_filter]
  refine sum_congr rfl fun i _ => ?_
  simp only [q, parts, mem_filter, mem_univ, true_and]
  obtain ⟨a,b⟩ := tag d w i
  cases j <;> cases a <;> cases b <;> simp


section Rows

variable (x y : Word n) (k : Constants) (v : Reference)
    (d : Planes.Decomposition (low x v.g) (low y v.g))
    (a : ℝ) (i : Row) {δ : ℝ}

theorem first_power (w : ℝ) (b c : Bool) :
    measuredPower x d w false b c = direct₁ x y d w b c := by
  simp only [measuredPower, FrameLabel.direct, Bool.false_eq_true, ↓reduceIte,
    OrthonormalBasis.reindex_apply, Equiv.symm_symm]
  rfl

theorem second_power (w : ℝ) (b c : Bool) :
    measuredPower y d w true b c = direct₂ x y d w b c := by
  rfl

theorem Dplus₁ (hv : Valid v δ) :
    0 ≤ pilotRef v (common x y k v d) (measured₁ x y k v d a i) -
      pilotH x (design d (width k v.g) false x v) := by
  let w := width k v.g
  apply sub_nonneg.mpr
  refine (bound x d w false v hv).trans_eq ?_
  rw [pilotRef, (moments₁ x y k v d a i).1, first_power x y v d, first_power x y v d,
    (common_power x y d w false).1]
  rw [← add_assoc]
  exact congrArg (· + _) (add_right_comm _ _ _)

theorem Dplus₂ (hv : Valid v δ) :
    0 ≤ pilotRef v (common x y k v d) (measured₂ x y k v d a i) -
      pilotH y (design d (width k v.g) true y v) := by
  let w := width k v.g
  apply sub_nonneg.mpr
  refine (bound y d w true v hv).trans_eq ?_
  rw [pilotRef, (moments₂ x y k v d a i).1, second_power x y v d, second_power x y v d,
    (common_power x y d w false).2]
  rw [← add_assoc]
  exact congrArg (· + _) (add_right_comm _ _ _)

end Rows
end Six.FramePilotRef
