import Six.SyncLabelCov
import Six.SyncLabelBase
import Six.SyncLabelCost

/-! Disclosure of a coarse label before starting the synchronized path.
The low and high coordinates of the second word can have any joint law.
The first word is independent of it and of the randomized label. -/

noncomputable section
namespace Six.SyncLabel
open Six.Sync Six.Label Letters Letters.Channel Letters.Entropy Real Finset
open Letters.ShiftLaw

variable {ι α κ : Type} [Fintype ι] [Fintype α] [Fintype κ] {n : ℕ}

section Entropy
variable {p : Law ι} (s : Split p α) (q : Law κ)
  (x : κ → Space n) (z : ι → Space n) (t : α → Space n)

/-- Conditioning the enlarged index on its first coordinate. -/
def reveal [DecidableEq α] : Split (joint s) α where
  weight := s.weight
  post a := {
    prob := fun bi => if bi.1 = a then (s.post a).prob bi.2 else 0
    nonneg := fun bi => by split <;> [apply Law.nonneg; exact le_rfl]
    total := by simp [Fintype.sum_prod_type, Law.total] }
  mix bi := by simp [mul_ite, joint]

private theorem class_entropy [DecidableEq α] (a : α) :
    entropy (mix q ((reveal s).post a)) (fun ij => x ij.1 + (z ij.2.2 - t ij.2.1)) =
      entropy (mix q (s.post a)) (fun ij => x ij.1 + z ij.2) := by
  rw [← entropy_sub (mix q (s.post a)) (fun ij => x ij.1 + z ij.2) (t a)]
  have he : pdf (mix q ((reveal s).post a)) (fun ij => x ij.1 + (z ij.2.2 - t ij.2.1)) =
      pdf (mix q (s.post a)) (fun ij => x ij.1 + z ij.2 - t a) := by
    funext y
    simp only [← FiniteLabels.density_eq, FiniteLabels.density, Fintype.sum_prod_type,
      mix, reveal, ← add_sub_assoc]
    apply sum_congr rfl
    intro i _
    rw [sum_eq_single a]
    · simp
    · intro b _ h
      simp [h]
    · simp
  simp only [entropy, Entropy.loss, he]

/-- The extra observation costs at most the information in the label.
The shift in each class may be any vector. -/
theorem entropy_shift :
    2 * entropy (mix q p) (fun ij => x ij.1 + z ij.2) ≤
    2 * entropy (mix q (joint s)) (fun ij => x ij.1 + (z ij.2.2 - t ij.2.1)) +
      s.inputInfo := by
  classical
  have h₁ := (s.outputInfo_add_le q x z).trans (s.outputInfo_le_inputInfo z)
  have h₂ := ((reveal s).leftProd q).outputInfo_nonneg
    (fun ij => x ij.1 + (z ij.2.2 - t ij.2.1))
  simp only [Split.outputInfo, Split.leftProd, gaussian_eq, class_entropy] at h₁ h₂
  change 0 ≤ 2 * (_ - ∑ a, s.weight.prob a *
    entropy (mix q (s.post a)) (fun ij => x ij.1 + z ij.2)) at h₂
  linarith only [h₁, h₂]

end Entropy

variable (L : Fin n → Axis) (X Z : Word n) (s : Split Z.p α)

/-- The energy lost on a low coordinate is the energy of its class mean.
No high coordinate is shifted. -/
theorem energy_drop (k : Fin n) :
    energy (residual L Z s).p (residual L Z s).X k =
      energy Z.p Z.X k - ∑ a, s.weight.prob a * (m L Z s a k)^2 := by
  have hc (a : α) : (∑ i, (s.post a).prob i * (Z.X i k - m L Z s a k)^2) =
      (∑ i, (s.post a).prob i * (Z.X i k)^2) - (m L Z s a k)^2 := by
    have hu := coordMean Z s a k
    have hf (i : Z.I) : (s.post a).prob i * (Z.X i k - m L Z s a k)^2 =
        (s.post a).prob i * (Z.X i k)^2 -
          (s.post a).prob i * Z.X i k * (2 * m L Z s a k) +
          (s.post a).prob i * (m L Z s a k)^2 := by ring
    simp only [hf, sum_add_distrib, sum_sub_distrib, ← sum_mul, (s.post a).total,
      one_mul, ← hu]
    change _ - Z.μ s a k * (2 * (mask (L k) * Z.μ s a k)) +
      (mask (L k) * Z.μ s a k)^2 = _ - (mask (L k) * Z.μ s a k)^2
    cases L k <;> simp only [mask] <;> ring
  change (∑ ai : α × Z.I, s.weight.prob ai.1 * (s.post ai.1).prob ai.2 *
    (Z.X ai.2 k - m L Z s ai.1 k)^2) = _
  rw [Fintype.sum_prod_type]
  simp only [mul_assoc, ← mul_sum, hc, mul_sub, sum_sub_distrib, s.iterated, energy]

theorem energy_le (k : Fin n) :
    energy (residual L Z s).p (residual L Z s).X k ≤ energy Z.p Z.X k := by
  rw [energy_drop]
  exact sub_le_self _ (sum_nonneg fun a _ => mul_nonneg (s.weight.nonneg _) (sq_nonneg _))

theorem energy_high (k : Fin n) (hk : L k = .high) :
    energy (residual L Z s).p (residual L Z s).X k = energy Z.p Z.X k := by
  rw [energy_drop]
  have hm (a : α) : m L Z s a k = 0 := by
    change mask (L k) * Z.μ s a k = 0
    rw [hk, mask, zero_mul]
  simp [hm]

theorem joint_shift {A B : ℝ} (C : Fin n → Clock A B) (w : ℝ) :
    jointEntropy C X Z w ≤ jointEntropy C X (residual L Z s) w + s.inputInfo := by
  let t : α → Space n := fun a =>
    WithLp.toLp 2 fun k => invStd ((C k).s w) * m L Z s a k
  have he : reading C X (residual L Z s) w = fun ij : X.I × (α × Z.I) =>
      direct C X w ij.1 + (opposite C Z w ij.2.2 - t ij.2.1) := by
    funext ij
    apply congrArg (direct C X w ij.1 + ·)
    ext k
    exact mul_sub _ _ _
  rw [jointEntropy, jointEntropy, he, sub_add_eq_add_sub]
  exact sub_le_sub_right (entropy_shift s X.p (direct C X w) (opposite C Z w) t) _

variable {d q K : ℝ} (hd : 0 < d) (hdq : d ≤ q) (lam : ℝ)

theorem starting_shift :
    startingEntropy hd hdq lam L X Z ≤
      startingEntropy hd hdq lam L X (residual L Z s) + s.inputInfo := by
  have hc : (∑ k, Axis.start q d (energy X.p X.X k) (energy Z.p Z.X k) (L k)) ≤
      ∑ k, Axis.start q d (energy X.p X.X k)
        (energy (residual L Z s).p (residual L Z s).X k) (L k) := by
    refine sum_le_sum fun k _ => ?_
    cases hk : L k with
    | high => rw [energy_high L Z s k hk]
    | low P t T hp ht htT =>
      rw [Axis.start, Axis.start]
      exact sub_le_sub_left (div_le_div_of_nonneg_right
        (sub_le_sub_right (add_le_add_right
          (mul_le_mul_of_nonneg_left (energy_le L Z s k) (p_pos hp ht htT).le) _) _)
          (add_pos hp ht).le) _
  rw [startingEntropy, startingEntropy, add_right_comm _ _ s.inputInfo]
  exact add_le_add (joint_shift L X Z s _ _) hc

theorem label (hK : 0 < K)
    (hs : s.Optimal (fun i => (√K)⁻¹ • displacement L Z i) 2) :
    startingEntropy hd hdq lam L X Z ≤
      startingEntropy hd hdq lam L X (residual L Z s) +
        2*(∑ i, Z.p.prob i * ‖displacement L Z i‖^2)/K :=
  (starting_shift L X Z s hd hdq lam).trans
    (add_le_add_right (s.inputInfo_le_of_optimal _ hK hs) _)

open Six.SyncComplement (axisPower cross)
open Six.SyncGradient (CovLe)
open scoped RealInnerProductSpace

/-- Power in the original coordinates of the low displacement. -/
def power := ∑ k, axisPower (energy Z.p Z.X k) (L k)

theorem power_eq : power L Z = ∑ i, Z.p.prob i * ‖displacement L Z i‖^2 := by
  rw [power, ← total_displacement, SyncComplement.total, sum_comm]
  simp only [EuclideanSpace.real_norm_sq_eq, mul_sum]

theorem power_le : power L (residual L Z s) ≤ power L Z := by
  refine sum_le_sum fun k _ => ?_
  cases L k with
  | high => exact le_rfl
  | low P t T hp ht htt =>
    exact mul_le_mul_of_nonneg_left (energy_le L Z s k)
      (p_pos hp ht htt).le

theorem label_power (hK : 0 < K)
    (hs : s.Optimal (fun i => (√K)⁻¹ • displacement L Z i) 2) :
    startingEntropy hd hdq lam L X Z ≤
      startingEntropy hd hdq lam L X (residual L Z s) + 2 * power L Z / K := by
  rw [power_eq]
  exact label L X Z s hd hdq lam hK hs

/-- The same label works for every independent first word and every
high-coordinate heat. Its covariance estimate allows arbitrary dependence
between the second word and the high signal W. -/
structure Bounds (K : ℝ) : Prop where
  optimal : s.Optimal (fun i => (√K)⁻¹ • displacement L Z i) 2
  positive : ∀ a, 0 < s.weight.prob a
  classes : ∀ a, ClassBounds (displacement L Z) K 2 (s.post a)
  disclosure : s.inputInfo ≤ 2 * power L Z / K
  centered : power L (residual L Z s) ≤ power L Z
  label : ∀ (X : Word n) {d q : ℝ} (hd : 0 < d) (hdq : d ≤ q) (lam : ℝ),
    startingEntropy hd hdq lam L X Z ≤
      startingEntropy hd hdq lam L X (residual L Z s) + 2 * power L Z / K
  mgf : ∀ v : Space n, (∑ ai, (joint s).prob ai *
    exp ⟪v,displacement L (residual L Z s) ai⟫) ≤ exp (K*‖v‖^2/2)
  covariance : ∀ v : Space n, (∑ ai, (joint s).prob ai *
    ⟪v,displacement L (residual L Z s) ai⟫^2) ≤ K*‖v‖^2
  cross_bound : ∀ {κ E : Type} [Fintype κ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (e : OrthonormalBasis κ ℝ E) (W : Z.I → E) {K₀ : ℝ}, 0 ≤ K₀ →
    CovLe e Z.p W univ K₀ →
    cross e (joint s) (fun ai => W ai.2) (fun k ai => displacement L (residual L Z s) ai k) ≤
      2 * cross e Z.p W (fun k i => displacement L Z i k) +
      2*K₀ * (power L Z - power L (residual L Z s))

theorem bounds_of_optimal (hK : 0 < K)
    (hs : s.Optimal (fun i => (√K)⁻¹ • displacement L Z i) 2)
    (ha : ∀ a, 0 < s.weight.prob a) : Bounds L Z s K := by
  have hc : ∀ a, ClassBounds (displacement L Z) K 2 (s.post a) :=
    fun a => hs.classBounds hK (by norm_num) (ha a)
  refine ⟨hs, ha, hc, ?_, power_le L Z s, fun X _ _ hd hdq lam =>
    label_power L X Z s hd hdq lam hK hs, displacement_mgf L Z s hc,
    displacement_covariance L Z s hc, ?_⟩
  · rw [power_eq]
    exact s.inputInfo_le_of_optimal _ hK hs
  · intro κ E _ _ _ e W K₀ hK₀ hW
    exact cross_bound L Z s e W hK₀ hW

theorem exists_bounds (hK : 0 < K) :
    ∃ (α : Type) (_ : Fintype α) (s : Split Z.p α),
      Fintype.card α ≤ Fintype.card Z.I + 1 ∧ Bounds L Z s K := by
  obtain ⟨α, _, s, hk, hs, ha, _⟩ :=
    exists_label (displacement L Z) Z.p hK (by norm_num : (1:ℝ) < 2)
  exact ⟨α, inferInstance, s, hk, bounds_of_optimal L Z s hK hs ha⟩

end Six.SyncLabel
