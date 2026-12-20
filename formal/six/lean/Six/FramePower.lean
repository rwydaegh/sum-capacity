import Six.FrameCov

/-!
# Power changes on paired planes and total high energy

The words may have dependent coordinates. Uncorrelatedness between
the original high and low subspaces is enough to evaluate the change
under each rotation.
-/

noncomputable section
namespace Six.FrameCov

open Letters.Channel MeasureTheory Finset Real
open scoped RealInnerProductSpace

variable {n : ℕ} (x y : Word n) {g κ : ℝ}

/-- The unscaled second moment measured along v. -/
def axisPower (v : Space n) := ⟪v, x.cov v⟫

theorem axisPower_sum (v : Space n) :
    axisPower x v = ∑ i, x.p.prob i * ⟪v, x.X i⟫ ^ 2 := x.cov_sq v

theorem axisPower_integral (v : Space n) :
    axisPower x v = ∫ i, ⟪v, x.X i⟫ ^ 2 ∂x.p.dist := by
  rw [axisPower_sum, Letters.Entropy.Law.integral_dist]
  rfl

theorem axis_bounds (hg : 0 ≤ g) (hc : Capped g κ x y)
    {a b : Space n} {s c : ℝ} (h : Planes.Angle (low x g) (low y g) a b s c) :
    1 / 2 ≤ g * axisPower x a ∧ g * axisPower x b ≤ 1 / 2 := by
  have ha := high x g hg h.high
  have hb := low_le x g (sigma_le x y g hg hc) h.low
  rw [h.norm_a, one_pow, sigma_inner] at ha
  rw [h.norm_b, one_pow, sigma_inner] at hb
  exact ⟨ha, hb⟩

private theorem combination {a b : Space n} (ho : ⟪a, x.cov b⟫ = 0) (c s : ℝ) :
    axisPower x (c • a + s • b) = c ^ 2 * axisPower x a + s ^ 2 * axisPower x b := by
  have ho' : ⟪b, x.cov a⟫ = 0 := by
    rw [real_inner_comm, x.cov_symmetric.apply_clm, ho]
  simp only [axisPower, map_add, map_smul, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, ho, ho']
  ring

theorem angle_power (hg : 0 < g) (hc : Capped g κ x y)
    {a b : Space n} {s c : ℝ} (h : Planes.Angle (low x g) (low y g) a b s c) :
    axisPower x a - axisPower x (c • a - s • b) = s ^ 2 * (axisPower x a - axisPower x b) ∧
    axisPower x (s • a + c • b) - axisPower x b = s ^ 2 * (axisPower x a - axisPower x b) ∧
    0 ≤ s ^ 2 * (axisPower x a - axisPower x b) := by
  have ho := high_low x g h.high h.low
  rw [sigma_inner] at ho
  have hz := (mul_eq_zero.mp ho).resolve_left hg.ne'
  obtain ⟨ha, hb⟩ := axis_bounds x y hg.le hc h
  rw [sub_eq_add_neg (c • a) (s • b), ← neg_smul, combination x hz, combination x hz, neg_sq]
  refine ⟨?_, ?_, mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (le_of_mul_le_mul_left
    (hb.trans ha) hg))⟩
  · linear_combination -axisPower x a * h.circle
  · linear_combination axisPower x b * h.circle

theorem geometry_power {ι : Type*} (hg : 0 < g) (hc : Capped g κ x y)
    (S : Finset ι) {a b : ι → Space n} {s c : ι → ℝ}
    (h : ∀ i ∈ S, Planes.Angle (low x g) (low y g) (a i) (b i) (s i) (c i)) :
    let Δ := ∑ i ∈ S, s i ^ 2 * (axisPower x (a i) - axisPower x (b i))
    (∑ i ∈ S, axisPower x (a i)) - (∑ i ∈ S, axisPower x (c i • a i - s i • b i)) = Δ ∧
    (∑ i ∈ S, axisPower x (s i • a i + c i • b i)) - (∑ i ∈ S, axisPower x (b i)) = Δ ∧
    0 ≤ Δ := by
  dsimp only
  rw [← sum_sub_distrib, ← sum_sub_distrib]
  exact ⟨sum_congr rfl fun i hi => (angle_power x y hg hc (h i hi)).1,
    sum_congr rfl fun i hi => (angle_power x y hg hc (h i hi)).2.1,
    sum_nonneg fun i hi => (angle_power x y hg hc (h i hi)).2.2⟩

theorem axisPower_total {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ (Space n)) :
    ∑ i, axisPower x (e i) = x.energy := by
  simp_rw [axisPower_sum]
  rw [sum_comm]
  simp only [← mul_sum, e.sum_sq_inner_right]
  rfl

/-- All the powers except that on the common low axes. -/
def nonLow (f : Bool → Bool → ℝ) : ℝ := f true false + f false true + f true true

open Frames

variable (d : Planes.Decomposition (low x g) (low y g)) (δ : ℝ)

/-- The high and low bits use the order of the first word for both senders. -/
def blockPower (f : d.Index → ℝ) (a b : Bool) : ℝ :=
  ∑ i, if tag d δ i = (a,b) then f i else 0

def power₁ := blockPower x y d δ (fun i => axisPower x (first d δ i))

def power₂ := blockPower x y d δ (fun i => axisPower y (second d (partner d δ i)))

theorem blockPower_sum (f : d.Index → ℝ) :
    ∑ i, f i = nonLow (blockPower x y d δ f) + blockPower x y d δ f false false := by
  unfold nonLow blockPower
  rw [← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  obtain ⟨a, b⟩ := tag d δ i
  cases a <;> cases b <;> simp

theorem split₁ : x.energy = nonLow (power₁ x y d δ) + power₁ x y d δ false false := by
  rw [← axisPower_total x (first d δ)]
  exact blockPower_sum x y d δ (fun i => axisPower x (first d δ i))

theorem split₂ : y.energy = nonLow (power₂ x y d δ) + power₂ x y d δ false false := by
  rw [← axisPower_total y (second d),
    ← Equiv.sum_comp (matching d δ) (fun i => axisPower y (second d i))]
  exact blockPower_sum x y d δ (fun i => axisPower y (second d (partner d δ i)))

theorem power₁_nonneg (a b : Bool) : 0 ≤ power₁ x y d δ a b :=
  sum_nonneg fun _ _ => ite_nonneg (x.cov_nonneg _) le_rfl

theorem power₂_nonneg (a b : Bool) : 0 ≤ power₂ x y d δ a b :=
  sum_nonneg fun _ _ => ite_nonneg (y.cov_nonneg _) le_rfl

theorem block_floor (f : d.Index → ℝ) (a b : Bool)
    (hf : ∀ i, tag d δ i = (a,b) → 1/4 ≤ g * f i) :
    (Frames.count d δ a b : ℝ) / 4 ≤ g * blockPower x y d δ f a b := by
  rw [Frames.count, Nat.cast_sum, Finset.sum_div, blockPower, mul_sum]
  refine sum_le_sum fun i _ => ?_
  by_cases h : tag d δ i = (a,b)
  · simpa only [h, ↓reduceIte, Nat.cast_one] using hf i h
  · simp [h]

theorem power₁_floor (hx : Bounds x g (newLow d δ)) (b : Bool) :
    (Frames.count d δ true b : ℝ) / 4 ≤ g * power₁ x y d δ true b := by
  refine block_floor x y d δ _ _ _ fun i hi => ?_
  have h : newLow d δ (first d δ i) = 0 := by
    simpa only [tag, decide_eq_true_eq] using congrArg Prod.fst hi
  simpa only [sigma_inner, axisPower, (first d δ).orthonormal.1, one_pow] using hx.high _ h

theorem power₂_floor (hy : Bounds y g (low y g)) (a : Bool) :
    (Frames.count d δ a true : ℝ) / 4 ≤ g * power₂ x y d δ a true := by
  refine block_floor x y d δ _ _ _ fun i hi => ?_
  have h : low y g (second d (partner d δ i)) = 0 := by
    simpa only [tag, decide_eq_true_eq] using congrArg Prod.snd hi
  simpa only [sigma_inner, axisPower, (second d).orthonormal.1, one_pow] using hy.high _ h

/-- Trace bound on the actual two frames. Each common high direction
contributes twice. The low moments on noncommon axes are nonnegative. -/
theorem geometry_energy {δ : ℝ} (hg : 0 ≤ g) (hc : Capped g κ x y) (hκ : 0 ≤ κ)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1 / 2) (hk : κ * δ ≤ 1 / 4)
    (d : Planes.Decomposition (low x g) (low y g)) :
    ((n₁ d δ : ℝ) + n₂ d δ + 2 * nE d δ) / 4 ≤
      g * (nonLow (power₁ x y d δ) + nonLow (power₂ x y d δ)) := by
  obtain ⟨hx, hy, _⟩ := geometry_cov x y g hg hc hκ hδ hδ' hk d
  unfold nonLow n₁ n₂ nE
  linarith only [power₁_floor x y d δ hx false, power₁_floor x y d δ hx true,
    power₂_floor x y d δ hy false, power₂_floor x y d δ hy true,
    mul_nonneg hg (power₁_nonneg x y d δ false true),
    mul_nonneg hg (power₂_nonneg x y d δ true false)]

end Six.FrameCov
