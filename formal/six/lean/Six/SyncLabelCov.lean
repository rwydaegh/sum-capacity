import Six.SyncLabelBase
import Six.SyncComplement
import Six.LabelClass

/-! Lift the classwise displacement estimates to the original word and
the joint law of its label and letter. The high word is unchanged.
The covariance comparison uses the actual loss of low-coordinate energy. -/

noncomputable section
namespace Six.SyncLabel
open Letters Letters.Entropy Letters.Channel Real Finset
open Six.Sync Six.SyncGradient
open Six.SyncComplement (cross axisPower)
open scoped RealInnerProductSpace

variable {n : ℕ} {α : Type} [Fintype α]
    (L : Fin n → Axis) (Z : Word n) (s : Label.Split Z.p α)

theorem joint_fiber_sum (f : α × Z.I → ℝ) :
    (∑ ai, (joint s).prob ai * f ai) =
      ∑ a, s.weight.prob a * ∑ i, (s.post a).prob i * f (a,i) := by
  simp only [Fintype.sum_prod_type, joint, mul_sum, mul_assoc]

theorem joint_word_sum (f : Z.I → ℝ) :
    (∑ ai, (joint s).prob ai * f ai.2) = ∑ i, Z.p.prob i * f i := by
  simp only [Fintype.sum_prod_type, joint]
  rw [sum_comm]
  simp only [← sum_mul, s.mix]

private theorem scale_mask (l : Axis) : scale l * mask l = scale l := by
  cases l <;> simp [scale, mask]

theorem displacement_coord (i : Z.I) (k : Fin n) :
    displacement L Z i k = scale (L k) * Z.X i k := rfl

theorem displacement_centered (a : α) (i : Z.I) :
    displacement L (residual L Z s) (a,i) = Label.centered (s.post a) (displacement L Z) i := by
  ext k
  have he : (∑ j, (s.post a).prob j • displacement L Z j) k =
      scale (L k) * Z.μ s a k := by
    change EuclideanSpace.proj k (∑ j, (s.post a).prob j • displacement L Z j) = _
    rw [map_sum, coordMean, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    change (s.post a).prob j * (scale (L k) * Z.X j k) = _
    ring
  change scale (L k) * (Z.X i k - mask (L k) * Z.μ s a k) =
    scale (L k) * Z.X i k - (∑ j, (s.post a).prob j • displacement L Z j) k
  rw [he, mul_sub, ← mul_assoc, scale_mask]

theorem displacement_mgf {K : ℝ} (hc : ∀ a, Label.ClassBounds (displacement L Z) K 2 (s.post a))
    (v : Space n) :
    (∑ ai, (joint s).prob ai * exp ⟪v,displacement L (residual L Z s) ai⟫) ≤
      exp (K*‖v‖^2/2) := by
  rw [joint_fiber_sum]
  have h (a : α) := (hc a).mgf v
  calc
    _ ≤ ∑ a, s.weight.prob a * exp (K*‖v‖^2/2) := by
      refine sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ (s.weight.nonneg a)
      simpa only [displacement_centered, show (2:ℝ)-1 = 1 by norm_num, one_mul] using h a
    _ = _ := by rw [← sum_mul, s.weight.total, one_mul]

theorem displacement_covariance {K : ℝ}
    (hc : ∀ a, Label.ClassBounds (displacement L Z) K 2 (s.post a)) (v : Space n) :
    (∑ ai, (joint s).prob ai * ⟪v,displacement L (residual L Z s) ai⟫^2) ≤ K*‖v‖^2 := by
  rw [joint_fiber_sum]
  calc
    _ ≤ ∑ a, s.weight.prob a * (K*‖v‖^2) := by
      refine sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ (s.weight.nonneg a)
      simpa only [displacement_centered, show (2:ℝ)-1 = 1 by norm_num, one_mul]
        using (hc a).covariance v
    _ = _ := by rw [← sum_mul, s.weight.total, one_mul]

theorem total_displacement :
    SyncComplement.total Z.p (fun k i => displacement L Z i k) =
      ∑ k, axisPower (energy Z.p Z.X k) (L k) := by
  unfold SyncComplement.total
  refine sum_congr rfl fun k _ => ?_
  simp only [displacement_coord, mul_pow, mul_left_comm (Z.p.prob _) (scale (L k)^2), ← mul_sum]
  cases L k with
  | high => simp [axisPower,scale]
  | low P t T hp ht htt => simp only [axisPower,scale,sq_sqrt (p_pos hp ht htt).le,energy]


/-- For any test vector, orthogonal decomposition within each class
removes precisely the squared conditional mean. -/
theorem displacement_covariance_le (v : Space n) :
    (∑ ai, (joint s).prob ai * ⟪v,displacement L (residual L Z s) ai⟫^2) ≤
      ∑ i, Z.p.prob i * ⟪v,displacement L Z i⟫^2 := by
  rw [joint_fiber_sum, ← s.iterated (fun i => ⟪v,displacement L Z i⟫^2)]
  refine sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ (s.weight.nonneg a)
  let A := ∑ i, (s.post a).prob i * ⟪v,displacement L Z i⟫
  have he (i : Z.I) : ⟪v,displacement L (residual L Z s) (a,i)⟫ =
      ⟪v,displacement L Z i⟫ - A := by
    simp only [displacement_centered, Label.centered, inner_sub_right, inner_sum,
      real_inner_smul_right, A]
  have hu (z : ℝ) : (z-A)^2 = z^2 - z*(2*A) + A^2 := by ring
  simp only [he, hu, mul_add, mul_sub, sum_add_distrib, sum_sub_distrib,
    ← mul_assoc, ← sum_mul, (s.post a).total, one_mul]
  unfold A
  nlinarith only [sq_nonneg (∑ i, (s.post a).prob i * ⟪v,displacement L Z i⟫)]

def removed (k : Fin n) (ai : α × Z.I) : ℝ :=
  scale (L k) * Z.μ s ai.1 k

theorem residual_coord (k : Fin n) (ai : α × Z.I) :
    displacement L (residual L Z s) ai k = displacement L Z ai.2 k - removed L Z s k ai := by
  change scale (L k) * (Z.X ai.2 k - mask (L k) * Z.μ s ai.1 k) =
    scale (L k) * Z.X ai.2 k - scale (L k) * Z.μ s ai.1 k
  rw [mul_sub, ← mul_assoc, scale_mask]

theorem orthogonal_removed (k : Fin n) :
    ∑ ai, (joint s).prob ai *
      ((displacement L Z ai.2 k - removed L Z s k ai) * removed L Z s k ai) = 0 := by
  rw [joint_fiber_sum]
  refine sum_eq_zero fun a _ => ?_
  have he : (∑ i, (s.post a).prob i * displacement L Z i k) = scale (L k) * Z.μ s a k := by
    rw [coordMean, mul_sum]
    exact sum_congr rfl fun i _ => mul_left_comm _ _ _
  simp only [removed, ← mul_assoc, ← sum_mul, mul_sub, sum_sub_distrib,
    (s.post a).total, he, one_mul, sub_self, zero_mul, mul_zero]

variable {κ E : Type*} [Fintype κ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (e : OrthonormalBasis κ ℝ E) (W : Z.I → E) {K₀ : ℝ}

theorem joint_covLe (hW : CovLe e Z.p W univ K₀) :
    CovLe e (joint s) (fun ai => W ai.2) univ K₀ := by
  intro u
  rw [joint_word_sum Z s (fun i => (∑ j, u j * ⟪e j, W i⟫)^2)]
  exact hW u

theorem joint_cross :
    cross e (joint s) (fun ai => W ai.2) (fun k ai => displacement L Z ai.2 k) =
      cross e Z.p W (fun k i => displacement L Z i k) := by
  unfold SyncComplement.cross
  refine sum_congr rfl fun k _ => sum_congr rfl fun j _ => ?_
  rw [joint_word_sum Z s (fun i => displacement L Z i k * ⟪e j,W i⟫)]

theorem joint_total :
    SyncComplement.total (joint s) (fun k ai => displacement L Z ai.2 k) =
      ∑ k, axisPower (energy Z.p Z.X k) (L k) := by
  rw [← total_displacement]
  exact sum_congr rfl fun k _ => joint_word_sum Z s (fun i => (displacement L Z i k)^2)

/-- The cross-covariance cost is paid by the drop in physical displacement
power. W may depend on the input letter and need not be independent of D. -/
theorem cross_bound (hK : 0 ≤ K₀) (hW : CovLe e Z.p W univ K₀) :
    cross e (joint s) (fun ai => W ai.2) (fun k ai => displacement L (residual L Z s) ai k) ≤
      2 * cross e Z.p W (fun k i => displacement L Z i k) +
      2*K₀ * ((∑ k, axisPower (energy Z.p Z.X k) (L k)) -
        ∑ k, axisPower (energy (residual L Z s).p (residual L Z s).X k) (L k)) := by
  have he : (fun (k : Fin n) (ai : α × Z.I) => displacement L Z ai.2 k) - removed L Z s =
      (fun k ai => displacement L (residual L Z s) ai k) :=
    funext fun k => funext fun ai => (residual_coord L Z s k ai).symm
  have hb := SyncComplement.covariance e (joint s) (fun ai => W ai.2)
    (fun k ai => displacement L Z ai.2 k) (removed L Z s) hK
    (joint_covLe Z s e W hW) (orthogonal_removed L Z s)
  rw [joint_cross, joint_total, he] at hb
  rw [← total_displacement L (residual L Z s)]
  exact hb

/-- Every covariance bound on a block of the original displacement
passes to the same block after subtracting the class means. -/
theorem displacement_covLe {β : Type*} [Fintype β] (b : OrthonormalBasis β ℝ (Space n))
    (l : Finset β) {ρ : ℝ} (hd : CovLe b Z.p (displacement L Z) l ρ) :
    CovLe b (joint s) (displacement L (residual L Z s)) l ρ := by
  intro u
  have he := displacement_covariance_le L Z s (∑ j ∈ l, u j • b j)
  simp only [sum_inner, real_inner_smul_left] at he
  exact he.trans (hd u)

/-- The exponential moment estimate remains valid in every class,
before averaging over the label. -/
theorem class_mgf {K : ℝ} (a : α)
    (hc : Label.ClassBounds (displacement L Z) K 2 (s.post a)) (v : Space n) :
    (∑ i, (s.post a).prob i * exp ⟪v,displacement L (residual L Z s) (a,i)⟫) ≤
      exp (K*‖v‖^2/2) := by
  simpa only [displacement_centered, show (2:ℝ)-1 = 1 by norm_num, one_mul] using hc.mgf v

theorem class_covariance {K : ℝ} (a : α)
    (hc : Label.ClassBounds (displacement L Z) K 2 (s.post a)) (v : Space n) :
    (∑ i, (s.post a).prob i * ⟪v,displacement L (residual L Z s) (a,i)⟫^2) ≤ K*‖v‖^2 := by
  simpa only [displacement_centered, show (2:ℝ)-1 = 1 by norm_num, one_mul] using hc.covariance v

end Six.SyncLabel
