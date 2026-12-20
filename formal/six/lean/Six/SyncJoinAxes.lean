import Six.SyncJoinFinite
import Six.SyncFast

/-! Split the full covariance sums into low and high coordinates.
The weights converting low variances to displacement powers also
convert the cross block to the physical covariance penalty. -/

noncomputable section
namespace Six.SyncJoin
open Letters Letters.Channel Real Sync SyncGradient Finset
open scoped RealInnerProductSpace

def lows (n m : ℕ) := (univ : Finset (Fin n)).map
  (⟨Fin.castAdd m, Fin.castAdd_injective _ _⟩ : Fin n ↪ Fin (n+m))

def highs (n m : ℕ) := (univ : Finset (Fin m)).map
  (⟨Fin.natAdd n, Fin.natAdd_injective _ _⟩ : Fin m ↪ Fin (n+m))

variable {n m : ℕ}

theorem split_axes (n m : ℕ) : Disjoint (lows n m) (highs n m) ∧ lows n m ∪ highs n m = univ := by
  constructor
  · rw [disjoint_left]
    intro i hi hj
    obtain ⟨a,_,ha⟩ := mem_map.mp hi
    obtain ⟨b,_,hb⟩ := mem_map.mp hj
    have hc : Fin.castAdd m a = Fin.natAdd n b := ha.trans hb.symm
    have hv := congrArg Fin.val hc
    change a.val = n+b.val at hv
    omega
  · ext i
    simp only [mem_union, mem_univ, iff_true]
    refine Fin.addCases (fun a => ?_) (fun b => ?_) i
    · exact Or.inl (mem_map.mpr ⟨a,mem_univ _,rfl⟩)
    · exact Or.inr (mem_map.mpr ⟨b,mem_univ _,rfl⟩)

theorem low_sum (f : Fin (n+m) → ℝ) :
    ∑ i ∈ lows n m, f i = ∑ i : Fin n, f (Fin.castAdd m i) := sum_map _ _ _

theorem high_sum (f : Fin (n+m) → ℝ) :
    ∑ i ∈ highs n m, f i = ∑ i : Fin m, f (Fin.natAdd n i) := sum_map _ _ _

namespace Setup
variable (s : Setup n m) (Z : Word (n+m))

def weight : Fin (n+m) → ℝ := cat s.a (fun _ : Fin m => 1)

theorem low_power_eq :
    (∑ i ∈ lows n m, s.weight i * C (axes (n+m)) Z.p Z.X i i) = SyncLabel.power s.L Z := by
  rw [low_sum, SyncLabel.power, Fin.sum_univ_add]
  simp only [weight, L, cat_left, cat_right, SyncComplement.axisPower, sum_const_zero,
    add_zero, C_diag, HeatBlocks.energy, axes, EuclideanSpace.basisFun_inner, Sync.energy, a]

theorem cross_eq :
    (∑ i ∈ lows n m, s.weight i * ∑ j ∈ highs n m, C (axes (n+m)) Z.p Z.X i j ^ 2) =
      s.wordCov Z := by
  rw [low_sum, wordCov, SyncComplement.cross, Fin.sum_univ_add]
  have hz (i : Fin m) (z : Z.I) : SyncLabel.displacement s.L Z z (Fin.natAdd n i) = 0 := by
    rw [SyncLabel.displacement_coord, L, cat_right, SyncLabel.scale, zero_mul]
  simp only [hz, zero_mul, mul_zero, sum_const_zero, zero_pow (by decide : 2 ≠ 0), add_zero]
  refine sum_congr rfl fun i _ => ?_
  rw [high_sum, mul_sum, weight, cat_left]
  refine sum_congr rfl fun j _ => ?_
  have hd (z : Z.I) :
      SyncLabel.displacement s.L Z z (Fin.castAdd m i) = √(s.a i) * Z.X z (Fin.castAdd m i) := by
    rw [SyncLabel.displacement_coord, L, cat_left]
    rfl
  have he (z : Z.I) : ⟪axes m j, right (n := n) (m := m) Z z⟫ = Z.X z (Fin.natAdd n j) := by
    rw [axes, EuclideanSpace.basisFun_inner]
    rfl
  simp only [hd, he, C, axes, EuclideanSpace.basisFun_inner, mul_assoc,
    mul_left_comm (Z.p.prob _) (√(s.a i)), ← mul_sum, mul_pow, sq_sqrt (s.a_pos i).le]

theorem opposite_cross (ha : ∀ i, 1 ≤ s.a i) :
    (∑ j ∈ highs n m, ∑ i ∈ lows n m, C (axes (n+m)) Z.p Z.X j i ^ 2) ≤ s.wordCov Z := by
  rw [← cross_eq]
  refine cross_le_scaled _ _ _ _ _ _ fun i hi => ?_
  obtain ⟨j,_,rfl⟩ := mem_map.mp hi
  change 1 ≤ s.weight (Fin.castAdd m j)
  rw [weight, cat_left]
  exact ha j

end Setup
end Six.SyncJoin
