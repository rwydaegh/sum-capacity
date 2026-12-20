import Six.FineAxis

/-! The diagonal version of the sharp correlation estimate. The two
noise covariances and the reference increment share an orthonormal
basis. Between the two noises, insert the largest common scaling of
the final covariance needed to dominate the initial covariance. -/

noncomputable section

namespace Six.FineDiagonal

open MeasureTheory ProbabilityTheory Letters Letters.Entropy Finset Real
open FineRotation FineAxis
open scoped RealInnerProductSpace

variable {ι κ E : Type*} [Fintype ι] [Fintype κ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (e : OrthonormalBasis κ ℝ E) (q : Law ι) (x : ι → E)
    (Q S T : κ → ℝ) (k : κ)

/-- The letter in coordinates normalized by the standard deviations. -/
def centers (i : ι) := diag e (fun j => (√(S j))⁻¹) (x i)

/-- The kth component of the negative score minus the reference
score, evaluated at the noisy letter in the original coordinates. -/
def relative (i : ι) (z : E) :=
  (√(S k))⁻¹ * ⟪e k, ShiftLaw.score q (centers e x S) (centers e x S i + z)⟫ -
    (Q k + S k)⁻¹ * ⟪e k, x i + diag e (fun j => √(S j)) z⟫

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local notation "γ" => stdGaussian E

/-- Relative Fisher information of a single coordinate. -/
def J := ∑ i, q.prob i * ∫ z, relative e q x Q S k i z ^ 2 ∂γ

omit [BorelSpace E] in
theorem energy_eq_of_pos (hp : 0 < Q k + S k) (hs : 0 < S k) :
    energy e k q (centers e x S) ((Q k + S k) * (√(S k))⁻¹) (√(S k)) =
      (Q k + S k) ^ 2 * J e q x Q S k := by
  have he (i : ι) (z : E) :
      ⟪e k, FineScore.value q (centers e x S) ((Q k + S k) * (√(S k))⁻¹) (√(S k)) i z⟫ =
        (Q k + S k) * relative e q x Q S k i z := by
    have hr := sqrt_pos.mpr hs
    simp only [FineScore.value, FineScore.rel, relative, inner_sub_right, inner_add_right,
      real_inner_smul_right, centers, diag_inner]
    field_simp
  unfold energy J
  simp_rw [axis, proj_sq, he, mul_pow, integral_const_mul, mul_left_comm (q.prob _) ((Q k + S k)^2),
    ← mul_sum]

omit [BorelSpace E] in
theorem energy_eq (hQ : 0 ≤ Q k) (hs : 0 < S k) :
    energy e k q (centers e x S) ((Q k + S k) * (√(S k))⁻¹) (√(S k)) =
      (Q k + S k) ^ 2 * J e q x Q S k :=
  energy_eq_of_pos e q x Q S k (add_pos_of_nonneg_of_pos hQ hs) hs

omit [Fintype ι] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem center_change (hs : ∀ i, 0 < S i) (ht : ∀ i, 0 < T i) (i : ι) :
    centers e x T i = diag e (fun j => √(S j) / √(T j)) (centers e x S i) := by
  apply e.repr.injective
  ext j
  simp only [OrthonormalBasis.repr_apply_apply, centers, diag_inner]
  have h₁ := sqrt_pos.mpr (hs j)
  have h₂ := sqrt_pos.mpr (ht j)
  field_simp

private theorem scale_change {s t : ℝ} (p : ℝ) (hs : 0 < s) (ht : 0 < t) :
    √s / √t * ((p+s) * (√s)⁻¹ - √s) = (p+t) * (√t)⁻¹ - √t ∧
    √t * (√s / √t) = √s := by
  have h₁ := sqrt_pos.mpr hs
  have h₂ := sqrt_pos.mpr ht
  constructor
  · field_simp
    rw [sq_sqrt hs.le, sq_sqrt ht.le]
    ring
  · field_simp

/-- Increasing the noise in any set of coordinates decreases the
scaled relative Fisher information of each coordinate. -/
theorem monotone_of_pos (hQ : 0 < Q k + S k) (hs : ∀ i, 0 < S i) (hst : ∀ i, S i ≤ T i) :
    (Q k + T k) ^ 2 * J e q x Q T k ≤ (Q k + S k) ^ 2 * J e q x Q S k := by
  have ht (i : κ) := (hs i).trans_le (hst i)
  let a (i : κ) := √(S i) / √(T i)
  let b (i : κ) := √(1 - (a i)^2)
  have h (i : κ) : (a i)^2 + (b i)^2 = 1 := by
    have he : (a i)^2 ≤ 1 := by
      unfold a
      rw [div_pow, sq_sqrt (hs i).le, sq_sqrt (ht i).le]
      exact (div_le_one (ht i)).mpr (hst i)
    unfold b
    rw [sq_sqrt (sub_nonneg.mpr he)]
    ring
  obtain ⟨h₁, h₂⟩ := scale_change (Q k) (hs k) (ht k)
  have hB := hQ.trans_le (add_le_add_right (hst k) (Q k))
  rw [← energy_eq_of_pos e q x Q T k hB (ht k), ← energy_eq_of_pos e q x Q S k hQ (hs k)]
  exact decrease e k q _ _ h (center_change e x S T hs ht) h₁ h₂

theorem monotone (hQ : 0 ≤ Q k) (hs : ∀ i, 0 < S i) (hst : ∀ i, S i ≤ T i) :
    (Q k + T k) ^ 2 * J e q x Q T k ≤ (Q k + S k) ^ 2 * J e q x Q S k :=
  monotone_of_pos e q x Q S T k (add_pos_of_nonneg_of_pos hQ (hs k)) hs hst

variable {ρ l : ℝ}

/-- The two noises are proportional in this step. The centers at the
final noise level have the same attenuation in every direction. -/
private theorem common_scale (hQ : 0 ≤ Q k) (ht : ∀ i, 0 < T i)
    (hl : 0 < l) (hl' : l < 1) (hρ : 0 ≤ ρ)
    (hx : ∑ i, q.prob i • x i = 0) (hm : Heat.Correlation q (centers e x T) ρ) :
    (Q k + T k) ^ 2 * J e q x Q T k ≤
      (ρ + (1 - ρ) * l) * ((Q k + l * T k) ^ 2 * J e q x Q (fun i => l * T i) k) := by
  let U (i : κ) := l * T i
  have hu (i : κ) : 0 < U i := mul_pos hl (ht i)
  have he (i : κ) : √(U i) / √(T i) = √l := by
    unfold U
    rw [sqrt_mul hl.le, mul_div_cancel_right₀ _ (sqrt_pos.mpr (ht i)).ne']
  have hw (i : ι) : centers e x T i = √l • centers e x U i := by
    rw [center_change e x U T hu ht, show (fun j => √(U j) / √(T j)) = fun _ => √l from
      funext he, diag_const]
  have hz : (∑ i, q.prob i • centers e x T i) = 0 := by
    simp_rw [centers, ← map_smul, ← map_sum, hx, map_zero]
  have hscale := scale_change (Q k) (hu k) (ht k)
  rw [he k] at hscale
  have h := common e k q _ _ (sqrt_pos.mpr hl) (by simpa only [sqrt_one] using sqrt_lt_sqrt hl.le hl') hw
    hscale.1 hscale.2 hρ hz hm
  rw [sq_sqrt hl.le, energy_eq e q x Q T k hQ (ht k), energy_eq e q x Q U k hQ (hu k)] at h
  exact h

/-- A common upper bound l on the coordinate variance ratios suffices.
Increase the initial noise to l times the final noise, and then apply
the correlation estimate on the remainder of the path. -/
theorem factor (hQ : 0 ≤ Q k) (hs : ∀ i, 0 < S i) (ht : ∀ i, 0 < T i)
    (hl : ∀ i, S i / T i ≤ l) (hl' : l ≤ 1) (hρ : 0 ≤ ρ)
    (hx : ∑ i, q.prob i • x i = 0) (hm : Heat.Correlation q (centers e x T) ρ) :
    (Q k + T k) ^ 2 * J e q x Q T k ≤
      (ρ + (1 - ρ) * l) * ((Q k + S k) ^ 2 * J e q x Q S k) := by
  have hsu (i : κ) := (div_le_iff₀ (ht i)).mp (hl i)
  rcases hl'.eq_or_lt with rfl | hl'
  · rw [mul_one, add_sub_cancel, one_mul]
    exact monotone e q x Q S T k hQ hs (fun i => by simpa only [one_mul] using hsu i)
  have hl₀ := (div_pos (hs k) (ht k)).trans_le (hl k)
  have hc : 0 ≤ ρ + (1 - ρ) * l := by
    rw [show ρ + (1 - ρ) * l = l + (1-l)*ρ by ring]
    exact add_nonneg hl₀.le (mul_nonneg (sub_nonneg.mpr hl'.le) hρ)
  exact (common_scale e q x Q T k hQ ht hl₀ hl' hρ hx hm).trans
    (mul_le_mul_of_nonneg_left (monotone e q x Q S (fun i => l * T i) k hQ hs hsu) hc)

/-- The sharp estimate of relative Fisher information for diagonal
noise, with the largest coordinate variance ratio. -/
theorem correlation (hQ : ∀ i, 0 ≤ Q i)
    (hs : ∀ i, 0 < S i) (hst : ∀ i, S i ≤ T i) (hρ : 0 ≤ ρ)
    (hx : ∑ i, q.prob i • x i = 0) (hm : Heat.Correlation q (centers e x T) ρ) :
    let l := univ.sup' (show (univ : Finset κ).Nonempty from ⟨k, mem_univ k⟩) (fun i => S i / T i)
    (Q k + T k) ^ 2 * J e q x Q T k ≤
      (ρ + (1 - ρ) * l) * ((Q k + S k) ^ 2 * J e q x Q S k) := by
  have ht (i : κ) := (hs i).trans_le (hst i)
  exact factor e q x Q S T k (hQ k) hs ht
    (fun i => le_sup' (fun j => S j / T j) (mem_univ i))
    (sup'_le _ _ fun i _ => (div_le_one (ht i)).mpr (hst i)) hρ hx hm

end Six.FineDiagonal
