import Six.SyncJoinProfile
import Six.SyncJoinClocks

/-! Separate the interference in the heated reading into its low
displacement and a common multiple of the high coordinates. -/

noncomputable section
namespace Six.SyncHot
open MeasureTheory ProbabilityTheory Letters Letters.Channel Letters.Entropy
  HeatBlocks Real SyncJoin Sync Finset

theorem scalar_read {k s : ℝ} (hk : 0 < k) (hs : 0 < s) (x y : ℝ) :
    √k * (invStd k*x + invStd s*y) = x + √(k/s)*y := by
  rw [invStd_eq hk,invStd_eq hs,sqrt_div hk.le,mul_add,← mul_assoc,mul_inv_cancel₀
    (sqrt_pos.mpr hk).ne',one_mul,div_eq_mul_inv,mul_assoc]

variable {n m : ℕ} (s : Setup n m) (lam w : ℝ) (X Z : Word (n+m))

local notation "K" => s.directHeat lam w
local notation "O" => s.oppositeHeat lam w
local notation "d" => (n+m)

def lowPart (b : Z.I) : Space n :=
  rootMap (axes n) (fun i => K (Fin.castAdd m i) / O (Fin.castAdd m i))
    (fstMap n m (Z.X b))

variable (hk : ∀ i, 0 < s.directHeat lam w i) (ho : ∀ i, 0 < s.oppositeHeat lam w i)
include hk ho

theorem reading_eq {u : ℝ} (hu : 0 ≤ u) (hv : ∀ i : Fin m,
    K (Fin.natAdd n i) / O (Fin.natAdd n i) = u^2) :
    rootMap (axes d) K ∘ reading (s.run lam) X Z w =
      fun z => X.X z.1 + stack (lowPart s lam w Z z.2) (u • sndMap n m (Z.X z.2)) := by
  have he (z : X.I × Z.I) (i : Fin d) :
      rootMap (axes d) K (reading (s.run lam) X Z w z) i =
        X.X z.1 i + √(K i / O i) * Z.X z.2 i := by
    rw [root_apply]
    exact scalar_read (hk i) (ho i) _ _
  funext z
  apply stack_ext
  · intro i
    rw [Function.comp_apply,he,PiLp.add_apply,stack_left,lowPart,root_apply]
    rfl
  · intro i
    rw [Function.comp_apply,he,PiLp.add_apply,stack_right,hv,sqrt_sq hu,
      PiLp.smul_apply,smul_eq_mul]
    rfl

theorem low_cost {C : ℝ}
    (hl : ∀ i : Fin n, K (Fin.castAdd m i) / O (Fin.castAdd m i) ≤ C*s.a i) :
    (∫ b, ‖lowPart s lam w Z b‖^2 ∂Z.p.dist) ≤ C * SyncLabel.power s.L Z := by
  rw [SyncLabel.power_eq,Law.integral_dist,mul_sum]
  refine sum_le_sum fun b _ => ?_
  rw [smul_eq_mul,mul_left_comm C,← s.offset_word,s.offset_stack,stack_sq,norm_zero,zero_pow
    (by decide : 2 ≠ 0),add_zero]
  apply mul_le_mul_of_nonneg_left _ (Z.p.nonneg b)
  rw [lowPart,EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq,mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [root_apply,root_apply,mul_pow,mul_pow,sq_sqrt (div_pos (hk _) (ho _)).le,
    sq_sqrt (s.a_pos i).le,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hl i) (sq_nonneg _)

end Six.SyncHot
