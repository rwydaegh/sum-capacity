import Six.FrameMeasured
import Six.HeatBlocksContraction

/-! The unconditioned output entropy in the two own frames. Using the
joint diagonal reference retains the divergence of all four blocks,
including the common low axes. -/

noncomputable section

namespace Six.FrameOutput

open Letters.Channel Real Finset Frames FrameCov Comparison PhasePrice FrameBridge
open scoped RealInnerProductSpace

variable {n : ℕ} (x y : Word n) {g a : ℝ}

/-- The two words are independent and centered. Thus there is no
cross term even along a direction outside either spectral basis. -/
theorem join_axis (a : ℝ) (z : Space n) :
    axisPower (x.join y a) z = axisPower x z + a ^ 2 * axisPower y z := by
  have hc : ∑ j, y.p.prob j * ⟪z, y.X j⟫ = 0 := by
    simp_rw [← real_inner_smul_right, ← inner_sum, y.centered, inner_zero_right]
  have he (i : x.I) : ∑ j, y.p.prob j * ⟪z, x.X i + a • y.X j⟫ ^ 2 =
      ⟪z, x.X i⟫ ^ 2 + a ^ 2 * axisPower y z := by
    have step (j : y.I) :
        y.p.prob j * ⟪z, x.X i + a • y.X j⟫ ^ 2 =
        y.p.prob j * ⟪z, x.X i⟫ ^ 2 + (2 * a * ⟪z, x.X i⟫) * (y.p.prob j * ⟪z, y.X j⟫) +
          a ^ 2 * (y.p.prob j * ⟪z, y.X j⟫ ^ 2) := by
      rw [inner_add_right, real_inner_smul_right]
      ring
    simp only [step, sum_add_distrib, ← sum_mul, y.p.total, one_mul, ← mul_sum,
      hc, mul_zero, add_zero, axisPower_sum]
  rw [axisPower_sum]
  change ∑ ij : x.I × y.I, (x.p.prob ij.1 * y.p.prob ij.2) *
    ⟪z, x.X ij.1 + a • y.X ij.2⟫ ^ 2 = _
  rw [Fintype.sum_prod_type]
  simp only [mul_assoc, ← mul_sum, he, mul_add, sum_add_distrib,
    ← sum_mul, x.p.total, one_mul, axisPower_sum]

variable {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ (Space n))

def divergence (g a : ℝ) (r : ι → ℝ) :=
  HeatBlocks.D e (x.join y a).p (x.join y a).X (fun i => r i - g) (fun _ => g)

theorem divergence_nonneg (hg : 0 < g) (a : ℝ) (r : ι → ℝ) (hr : ∀ i, 0 < r i) :
    0 ≤ divergence x y e g a r := by
  apply HeatBlocks.D_nonneg
  · exact fun _ => hg
  · simpa only [sub_add_cancel]

theorem divergence_eq (hg : 0 < g) (ha : a ^ 2 = g) (r : ι → ℝ) :
    divergence x y e g a r =
      (∑ i, (log (r i) + (axisPower x (e i) + g * axisPower y (e i) + g) / r i - 1)) -
        (x.join y a).H g := by
  have h (i : ι) : HeatBlocks.energy e (x.join y a).p (x.join y a).X i =
      axisPower x (e i) + g * axisPower y (e i) := by
    rw [← ha, ← join_axis, axisPower_sum]
    rfl
  simp only [divergence, HeatBlocks.D, HeatBlocks.H_isotropic _ _ _ hg, h, sub_add_cancel,
    Heat.H, Word.H, Space, finrank_euclideanSpace_fin]

variable (k : Constants) (v : Reference) {δ : ℝ}

def reference : Bool → Bool → ℝ
  | true, false => K0 v.g v.s v.t
  | false, true => PhasePrice.H v.g v.s v.t
  | true, true => Ls v.g v.z
  | false, false => KL v.g v.p

theorem reference_pos (hv : Valid v δ) (i j : Bool) : 0 < reference v i j := by
  have hs : 0 < v.s := by
    linarith only [hv.hδ, (abs_lt.mp hv.near.s_close).1, exp_one_gt_two]
  have hz : 0 < v.z := by
    linarith only [hv.hδ, (abs_lt.mp hv.near.z_close).1, exp_one_gt_two]
  have hg := hv.hg
  have ht := hv.near.t_lo
  have hp := hv.hp
  cases i <;> cases j <;> simp only [reference, K0, PhasePrice.H, P0, C, Ls, K, KL, CL] <;> positivity

variable (d : Planes.Decomposition (low x v.g) (low y v.g))

def D₁ (a₁ : ℝ) :=
  divergence x y (first d (width k v.g)) v.g a₁
    (fun i => reference v (tag d (width k v.g) i).1 (tag d (width k v.g) i).2)

def D₂ (a₂ : ℝ) :=
  divergence y x ((Frames.second d).reindex (matching d (width k v.g)).symm) v.g a₂
    (fun i => reference v (tag d (width k v.g) i).2 (tag d (width k v.g) i).1)

theorem D₁_nonneg (a₁ : ℝ) (hv : Valid v δ) : 0 ≤ D₁ x y k v d a₁ :=
  divergence_nonneg _ _ _ hv.hg _ _ (fun _ => reference_pos v hv _ _)

theorem D₂_nonneg (a₂ : ℝ) (hv : Valid v δ) : 0 ≤ D₂ x y k v d a₂ :=
  divergence_nonneg _ _ _ hv.hg _ _ (fun _ => reference_pos v hv _ _)

private def part (g R N U V : ℝ) : ℝ :=
  N * log R + (U + g * V + N * g) / R - N

private theorem part_eq (w : ℝ) (r : Bool → Bool → ℝ) (p q : d.Index → ℝ) (l t : Bool) :
    (∑ i, if tag d w i = (l, t) then
      log (r (tag d w i).1 (tag d w i).2) +
        (p i + v.g * q i + v.g) / r (tag d w i).1 (tag d w i).2 - 1 else 0) =
    part v.g (r l t) (Frames.count d w l t) (blockPower x y d w p l t)
      (blockPower x y d w q l t) := by
  unfold part blockPower Frames.count
  rw [Nat.cast_sum, sum_mul, sum_mul, mul_sum, ← sum_add_distrib, ← sum_add_distrib,
    sum_div, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : tag d w i = (l, t) <;> simp [h]

private theorem regroup (w : ℝ) (r : Bool → Bool → ℝ) (p q : d.Index → ℝ) :
    let S := fun l t => part v.g (r l t) (Frames.count d w l t) (blockPower x y d w p l t)
      (blockPower x y d w q l t)
    (∑ i, (log (r (tag d w i).1 (tag d w i).2) +
      (p i + v.g * q i + v.g) / r (tag d w i).1 (tag d w i).2 - 1)) =
      S true false + S false true + S true true + S false false := by
  let f (i : d.Index) := log (r (tag d w i).1 (tag d w i).2) +
    (p i + v.g * q i + v.g) / r (tag d w i).1 (tag d w i).2 - 1
  dsimp only
  rw [← part_eq x y v d w r p q, ← part_eq x y v d w r p q, ← part_eq x y v d w r p q,
    ← part_eq x y v d w r p q]
  exact blockPower_sum x y d w f

private theorem part_K (hv : Valid v δ) (N U V : ℝ) :
    part v.g (K0 v.g v.s v.t) N U V =
      N * log (K0 v.g v.s v.t) +
      ((U - N * P0 v.g v.s) + v.g * (V - N * v.t)) / K0 v.g v.s v.t := by
  have hh : 0 < K0 v.g v.s v.t := reference_pos v hv true false
  rw [part, add_sub_assoc, div_sub' hh.ne']
  congr 2
  unfold K0
  ring

private theorem part_H (hv : Valid v δ) (N U V : ℝ) :
    part v.g (PhasePrice.H v.g v.s v.t) N U V =
      N * log (PhasePrice.H v.g v.s v.t) +
      ((U - N * v.t) + v.g * (V - N * P0 v.g v.s)) / PhasePrice.H v.g v.s v.t := by
  have hh : 0 < PhasePrice.H v.g v.s v.t := reference_pos v hv false true
  rw [part, add_sub_assoc, div_sub' hh.ne']
  congr 2
  unfold PhasePrice.H C
  ring

private theorem part_E (hv : Valid v δ) (N U V : ℝ) :
    part v.g (Ls v.g v.z) N U V =
      N * log (Ls v.g v.z) +
      ((v.g * U - N * v.z) + v.g * (v.g * V - N * v.z)) / (v.g * Ls v.g v.z) := by
  have hh : 0 < Ls v.g v.z := reference_pos v hv true true
  have hg := hv.hg
  rw [part, add_sub_assoc, div_sub' hh.ne', ← mul_div_mul_left _ (Ls v.g v.z) hg.ne']
  congr 2
  unfold Ls K
  field_simp
  ring

private theorem part_L (hv : Valid v δ) (N U V : ℝ) :
    part v.g (KL v.g v.p) N U V =
      N * log (KL v.g v.p) +
      ((U - N * v.p) + v.g * (V - N * v.p)) / KL v.g v.p := by
  have hh : 0 < KL v.g v.p := reference_pos v hv false false
  rw [part, add_sub_assoc, div_sub' hh.ne']
  congr 2
  unfold KL CL
  ring

variable (a₁ a₂ : ℝ) (i j : Row)

private theorem D₁_blocks (hg : 0 < v.g) (ha : a₁ ^ 2 = v.g) :
    let w := width k v.g
    let F (l t : Bool) := part v.g (reference v l t) (Frames.count d w l t)
      (power₁ x y d w l t) (direct₂ x y d w l t)
    D₁ x y k v d a₁ + (x.join y a₁).H v.g =
      F true false + F false true + F true true + F false false := by
  rw [D₁, divergence_eq x y _ hg ha, sub_add_cancel]
  exact regroup x y v d (width k v.g) (reference v)
    (fun z => axisPower x (first d (width k v.g) z))
    (fun z => axisPower y (first d (width k v.g) z))

private theorem D₂_blocks (hg : 0 < v.g) (ha : a₂ ^ 2 = v.g) :
    let w := width k v.g
    let F (l t : Bool) := part v.g (reference v t l) (Frames.count d w l t)
      (power₂ x y d w l t) (direct₁ x y d w l t)
    D₂ x y k v d a₂ + (y.join x a₂).H v.g =
      F true false + F false true + F true true + F false false := by
  rw [D₂, divergence_eq y x _ hg ha, sub_add_cancel]
  simp only [OrthonormalBasis.reindex_apply, Equiv.symm_symm]
  exact regroup x y v d (width k v.g) (fun l t => reference v t l)
    (fun z => axisPower y (Frames.second d (partner d (width k v.g) z)))
    (fun z => axisPower x (Frames.second d (partner d (width k v.g) z)))

/-- The diagonal reference identity at receiver one in its own axes. -/
theorem D₁_eq (hv : Valid v δ) (ha : a₁ ^ 2 = v.g) :
    D₁ x y k v d a₁ + (measured₁ x y k v d a₁ i).Y =
      fullRef v (common x y k v d) (measured₁ x y k v d a₁ i) (measured₂ x y k v d a₂ j) := by
  have hm := moments₂ x y k v d a₂ j
  rw [fullRef, AnglePrice.full, hm.1, hm.2]
  rw [show (measured₁ x y k v d a₁ i).Y = (x.join y a₁).H v.g from rfl,
    D₁_blocks x y k v d a₁ hv.hg ha]
  simp only [reference, part_K v hv, part_H v hv, part_E v hv, part_L v hv,
    (common_power x y d (width k v.g) true).2, (common_power x y d (width k v.g) false).2,
    measured₁, measured₂, common, FrameReadings.row₁, FrameReadings.row₂, FrameReadings.frame,
    FrameReadings.receiver, PhasePrice.full, n₁, n₂, nE, k₀]
  abel

/-- Receiver two uses the matched second frame, which reverses the two
single-user reference variances. -/
theorem D₂_eq (hv : Valid v δ) (ha : a₂ ^ 2 = v.g) :
    D₂ x y k v d a₂ + (measured₂ x y k v d a₂ j).Y =
      fullRef v (common x y k v d) (measured₂ x y k v d a₂ j) (measured₁ x y k v d a₁ i) := by
  have hm := moments₁ x y k v d a₁ i
  rw [fullRef, AnglePrice.full, hm.1, hm.2]
  rw [show (measured₂ x y k v d a₂ j).Y = (y.join x a₂).H v.g from rfl,
    D₂_blocks x y k v d a₂ hv.hg ha]
  simp only [reference, part_K v hv, part_H v hv, part_E v hv, part_L v hv,
    (common_power x y d (width k v.g) true).1, (common_power x y d (width k v.g) false).1,
    measured₁, measured₂, common, FrameReadings.row₁, FrameReadings.row₂, FrameReadings.frame,
    FrameReadings.receiver, PhasePrice.full, n₁, n₂, nE, k₀]
  abel

/-- The first full-output estimate allows any lower bound on the joint
divergence, including the joint divergence itself. -/
theorem full₁ (hv : Valid v δ) (ha : a₁ ^ 2 = v.g) (hD : i.D ≤ D₁ x y k v d a₁) :
    (measured₁ x y k v d a₁ i).Y ≤
      fullRef v (common x y k v d) (measured₁ x y k v d a₁ i) (measured₂ x y k v d a₂ j) -
        (measured₁ x y k v d a₁ i).D := by
  rw [le_sub_iff_add_le, add_comm, ← D₁_eq x y k v d a₁ a₂ i j hv ha]
  exact add_le_add_left hD _

theorem full₂ (hv : Valid v δ) (ha : a₂ ^ 2 = v.g) (hD : j.D ≤ D₂ x y k v d a₂) :
    (measured₂ x y k v d a₂ j).Y ≤
      fullRef v (common x y k v d) (measured₂ x y k v d a₂ j) (measured₁ x y k v d a₁ i) -
        (measured₂ x y k v d a₂ j).D := by
  rw [le_sub_iff_add_le, add_comm, ← D₂_eq x y k v d a₁ a₂ i j hv ha]
  exact add_le_add_left hD _

end Six.FrameOutput
