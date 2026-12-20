import Six.SyncEndpoint
import Six.LabelClass
import Six.SplitInfo
import Six.KernelInfo

/-! The auxiliary label preserves the high coordinates. On each low
coordinate it subtracts the mean in that class. The posterior law and
the label law together define a single centered finite word. -/
noncomputable section

namespace Six.SyncLabel
open Six.Sync Six.Label Letters Letters.Channel Letters.Entropy Real Finset

variable {ι α : Type} [Fintype ι] [Fintype α] {n : ℕ}

def joint {p : Law ι} (s : Split p α) : Law (α × ι) where
  prob ai := s.weight.prob ai.1 * (s.post ai.1).prob ai.2
  nonneg ai := mul_nonneg (s.weight.nonneg _) ((s.post _).nonneg _)
  total := by simp only [Fintype.sum_prod_type, ← mul_sum, Law.total, mul_one]

def scale : Axis → ℝ
  | .low P t T _ _ _ => √(p P T t)
  | .high => 0

def mask : Axis → ℝ
  | .low _ _ _ _ _ _ => 1
  | .high => 0

variable (L : Fin n → Axis) (Z : Word n) (s : Split Z.p α)

def displacement (i : Z.I) : Space n :=
  WithLp.toLp 2 fun k => scale (L k) * Z.X i k

def m (a : α) : Space n :=
  WithLp.toLp 2 fun k => mask (L k) * Z.μ s a k

theorem coordMean (a : α) (k : Fin n) :
    Z.μ s a k = ∑ i, (s.post a).prob i * Z.X i k := by
  change PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => ℝ) k
    (∑ i, (s.post a).prob i • Z.X i) = _
  rw [map_sum]
  exact sum_congr rfl fun _ _ => rfl

theorem centered_residual :
    (∑ ai, (joint s).prob ai • (Z.X ai.2 - m L Z s ai.1)) = 0 := by
  ext k
  let e := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => ℝ) k
  have hp := congrArg e Z.centered
  rw [map_sum, map_zero] at hp
  simp only [map_smul, smul_eq_mul] at hp
  change ∑ i, Z.p.prob i * Z.X i k = 0 at hp
  change e (∑ ai, (joint s).prob ai • (Z.X ai.2 - m L Z s ai.1)) = 0
  rw [map_sum, Fintype.sum_prod_type]
  change ∑ a, ∑ i, s.weight.prob a * (s.post a).prob i *
    (Z.X i k - mask (L k) * Z.μ s a k) = 0
  simp only [mul_assoc, mul_sub, sum_sub_distrib, ← mul_sum, ← sum_mul,
    Law.total, one_mul]
  have hs : ∑ a, s.weight.prob a * Z.μ s a k = 0 := by
    simp_rw [coordMean]
    exact (s.iterated (fun i => Z.X i k)).trans hp
  rw [s.iterated, hp]
  simp only [mul_left_comm _ (mask _), ← mul_sum, hs, mul_zero, sub_zero]

def residual : Word n where
  I := α × Z.I
  space := ⊤
  singleton := @MeasurableSingletonClass.mk _ ⊤ (fun _ => trivial)
  p := joint s
  X ai := Z.X ai.2 - m L Z s ai.1
  centered := centered_residual L Z s

end Six.SyncLabel
