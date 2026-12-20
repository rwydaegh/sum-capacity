import Six.FrameClean
import Six.HeatBlocksContraction

/-!
# The cost of the intermediate pilot

Compute the loss in the direct coordinates at the physical noise level.
At unit noise this agrees with the reference term used in both rows.
The same diagonal heat flow gives the ordering for every earlier pilot.
-/

noncomputable section
namespace Six.FramePilotRef

open Letters.Channel PilotCharge FrameBridge FrameLabel FrameCov Frames PhasePrice
open Comparison Finset Real
open scoped RealInnerProductSpace Classical

variable {n : ℕ} (x : Word n)

def atHeat (F : Design x) (q : Fin F.dimK → ℝ) (t : ℝ) :=
  HeatBlocks.D (EuclideanSpace.basisFun (Fin F.dimK) ℝ)
    x.p (unitCenters x F) q (fun _ => t)

theorem atHeat_anti (F : Design x) (q : Fin F.dimK → ℝ) (hq : ∀ i, 0 ≤ q i) :
    AntitoneOn (atHeat x F q) (Set.Ioi 0) := by
  let e := EuclideanSpace.basisFun (Fin F.dimK) ℝ
  have hd := fun t (ht : 0 < t) =>
    HeatBlocks.D_derivative_scalar e x.p (unitCenters x F) q ht
      (fun i => add_pos_of_nonneg_of_pos (hq i) ht)
  apply antitoneOn_of_deriv_nonpos (convex_Ioi _)
  · exact fun t ht => (hd t ht).continuousAt.continuousWithinAt
  · exact fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt
  intro t ht
  change deriv (fun u => HeatBlocks.D e x.p (unitCenters x F) q (fun _ => u)) t ≤ 0
  rw [(hd t (interior_subset ht)).deriv]
  exact neg_nonpos.mpr (sum_nonneg fun i _ => HeatBlocks.J_nonneg _ _ _ _ _ _)

theorem unit_cost (F : Design x) (q : Fin F.dimK → ℝ) (hq : ∀ i, 0 ≤ q i) :
    atHeat x F q 1 + pilotH x F =
      ∑ i, cost (q i) (∑ z, x.p.prob z * (F.pilot (x.X z) i)^2) := by
  let e := EuclideanSpace.basisFun (Fin F.dimK) ℝ
  have hh : HeatBlocks.H e x.p (unitCenters x F) (fun _ => 1) = pilotH x F := by
    have hc : FineDiagonal.centers e (unitCenters x F) (fun _ => 1) = unitCenters x F := by
      funext i
      simp [FineDiagonal.centers, FineRotation.diag_const]
    rw [HeatBlocks.H, hc, pilotH]
    simp [Space]
  change HeatBlocks.D e x.p (unitCenters x F) q (fun _ => 1) + _ = _
  rw [HeatBlocks.D, hh, sub_add_cancel]
  refine sum_congr rfl fun i _ => ?_
  have hi := hq i
  simp only [e, HeatBlocks.energy, unitCenters, EuclideanSpace.basisFun_inner, cost]
  rw [add_comm (q i) 1]
  field_simp
  ring

variable {P Q : Space n →ₗ[ℝ] Space n} (d : Planes.Decomposition P Q)
    (w : ℝ) (j : Bool) (v : Reference)

local notation "F" => design d w j x v

def powerAt (q : d.Index → ℝ) (i : Fin (F).dimK) :=
  q ((Fintype.equivFin ↥((parts d w j)ᶜ : Finset d.Index)).symm i).val

def power (i : d.Index) := if tag d w i = (!j,j) then P0 v.g v.s else v.p

theorem power_nonneg {δ : ℝ} (hv : Valid v δ) (i : d.Index) : 0 ≤ power d w j v i := by
  have hs : 0 < v.s := by
    linarith only [hv.hδ, (abs_lt.mp hv.near.s_close).1, exp_one_gt_d9]
  exact ite_nonneg (div_pos hs hv.hg).le hv.hp.le

def loss (t : ℝ) := atHeat x F (powerAt x d w j v (power d w j v)) t

theorem loss_anti {δ : ℝ} (hv : Valid v δ) :
    AntitoneOn (loss x d w j v) (Set.Ioi 0) :=
  atHeat_anti x F _ (fun _ => power_nonneg d w j v hv _)

theorem coordinate_cost (q : d.Index → ℝ) (hq : ∀ i, 0 ≤ q i) :
    atHeat x F (powerAt x d w j v q) 1 + pilotH x F =
      ∑ i ∈ (parts d w j)ᶜ, cost (q i) (axisPower x (FrameLabel.direct d w j i)) := by
  let S := (parts d w j)ᶜ
  let t (i : Fin (Fintype.card S)) := ((Fintype.equivFin S).symm i).val
  have he (i : Fin (Fintype.card S)) :
      (∑ z, x.p.prob z * ((design d w j x v).pilot (x.X z) i)^2) =
      axisPower x (FrameLabel.direct d w j (t i)) :=
    (axisPower_sum x (FrameLabel.direct d w j (t i))).symm
  refine (unit_cost x (design d w j x v) (q ∘ t) (fun i => hq (t i))).trans ?_
  change (∑ i : Fin (Fintype.card S), cost (q (t i)) (∑ z, x.p.prob z *
    ((design d w j x v).pilot (x.X z) i)^2)) = _
  simp_rw [he]
  rw [← Equiv.sum_comp (Fintype.equivFin S)
    (fun i => cost (q (t i)) (axisPower x (FrameLabel.direct d w j (t i))))]
  simp only [t, Equiv.symm_apply_apply]
  exact S.sum_attach (fun i => cost (q i) (axisPower x (FrameLabel.direct d w j i)))

theorem loss_unit {δ : ℝ} (hv : Valid v δ) :
    loss x d w j v 1 + pilotH x (design d w j x v) =
      (Frames.count d w (!j) j : ℝ) * log (C v.g v.s) +
      (measuredPower x d w j (!j) j - Frames.count d w (!j) j * P0 v.g v.s)/C v.g v.s +
      (k₀ d w * log (CL v.p) + (measuredPower x d w j false false - k₀ d w * v.p)/CL v.p) := by
  have hs : 0 < v.s := by
    linarith only [hv.hδ, (abs_lt.mp hv.near.s_close).1, exp_one_gt_d9]
  let q (i : d.Index) := if tag d w i = (!j,j) then P0 v.g v.s else v.p
  have hq (i) : 0 ≤ q i := ite_nonneg (div_pos hs hv.hg).le hv.hp.le
  refine (coordinate_cost x d w j v q hq).trans ?_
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

theorem loss₁ (hv : Valid v δ) :
    loss x d (width k v.g) false v 1 = pilotRef v (common x y k v d) (measured₁ x y k v d a i) -
      pilotH x (design d (width k v.g) false x v) := by
  let w := width k v.g
  apply eq_sub_iff_add_eq.mpr
  refine (loss_unit x d w false v hv).trans ?_
  rw [pilotRef, (moments₁ x y k v d a i).1, first_power x y v d, first_power x y v d,
    (common_power x y d w false).1]
  rw [← add_assoc]
  exact congrArg (· + _) (add_right_comm _ _ _)

theorem loss₂ (hv : Valid v δ) :
    loss y d (width k v.g) true v 1 = pilotRef v (common x y k v d) (measured₂ x y k v d a i) -
      pilotH y (design d (width k v.g) true y v) := by
  let w := width k v.g
  apply eq_sub_iff_add_eq.mpr
  refine (loss_unit y d w true v hv).trans ?_
  rw [pilotRef, (moments₂ x y k v d a i).1, second_power x y v d, second_power x y v d,
    (common_power x y d w false).2]
  rw [← add_assoc]
  exact congrArg (· + _) (add_right_comm _ _ _)

end Rows
end Six.FramePilotRef
