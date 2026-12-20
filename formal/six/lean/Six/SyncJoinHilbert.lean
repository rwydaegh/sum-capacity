import Six.SyncJoinClocks

/-! The two separate estimators live on a common noise space.
Weights from the two independent finite letters are built into the
Hilbert norm. Centering in the second letter makes the innovation
orthogonal to every function of the first letter and the noise. -/

noncomputable section
namespace Six.SyncJoin

open MeasureTheory ProbabilityTheory Letters Letters.Channel Letters.Entropy
  Real Finset
open scoped RealInnerProductSpace

abbrev Block (ι E : Type) := PiLp 2 (fun _ : ι => E)

namespace Block

variable {ι κ E : Type} [Fintype ι] [Fintype κ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p : Law ι) (q : Law κ)

def tensor (x : ι → κ → E) : Block (ι × κ) E :=
  WithLp.toLp 2 fun ab => √(p.prob ab.1 * q.prob ab.2) • x ab.1 ab.2

theorem tensor_inner (x y : ι → κ → E) :
    ⟪tensor p q x, tensor p q y⟫ =
      ∑ a, p.prob a * ∑ b, q.prob b * ⟪x a b,y a b⟫ := by
  rw [PiLp.inner_apply,Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun b _ => ?_
  simp only [tensor, WithLp.ofLp_toLp,real_inner_smul_left, real_inner_smul_right,
    ← mul_assoc, ← sq, sq_sqrt (mul_nonneg (p.nonneg a) (q.nonneg b))]

def first (x : ι → E) := tensor p q (fun a _ => x a)

def second (y : κ → E) := tensor p q (fun _ b => y b)

def mean (y : κ → E) := ∑ b, q.prob b • y b

def fluct (y : κ → E) := second p q (fun b => y b - mean q y)

theorem first_norm (x : ι → E) : ‖first p q x‖^2 = ∑ a, p.prob a * ‖x a‖^2 := by
  rw [← real_inner_self_eq_norm_sq,first,tensor_inner]
  simp only [real_inner_self_eq_norm_sq,← sum_mul, q.total,one_mul]

theorem second_inner (x y : κ → E) :
    ⟪second p q x,second p q y⟫ = ∑ b, q.prob b * ⟪x b,y b⟫ := by
  rw [second,second,tensor_inner,← sum_mul,p.total,one_mul]

theorem second_norm (y : κ → E) : ‖second p q y‖^2 = ∑ b, q.prob b * ‖y b‖^2 := by
  rw [← real_inner_self_eq_norm_sq,second_inner]
  simp only [real_inner_self_eq_norm_sq]

theorem centered_inner (y : κ → E) (x : E) :
    (∑ b, q.prob b * ⟪y b - mean q y,x⟫) = 0 := by
  simp only [inner_sub_left,mul_sub,sum_sub_distrib,← sum_mul,q.total,one_mul,
    mean,sum_inner,real_inner_smul_left,sub_self]

theorem orthogonal (y : κ → E) (x : ι → E) : ⟪fluct p q y,first p q x⟫ = 0 := by
  rw [fluct,second,first,tensor_inner]
  simp only [centered_inner,mul_zero,sum_const_zero]

theorem pair (x : ι → E) (y : κ → E) :
    ⟪fluct p q y, first p q x + second p q y⟫ = ‖fluct p q y‖^2 := by
  rw [inner_add_right,orthogonal,zero_add,fluct,second_inner,second_norm]
  conv_rhs =>
    enter [2,b]
    rw [← real_inner_self_eq_norm_sq,inner_sub_right,mul_sub]
  rw [sum_sub_distrib,centered_inner,sub_zero]

variable {τ : Type} [Fintype τ]

def rows (x : τ → E) : Block τ E := WithLp.toLp 2 x

omit [InnerProductSpace ℝ E] in
theorem rows_energy (x : τ → E) : ‖rows x‖^2 = ∑ i, ‖x i‖^2 :=
  PiLp.norm_sq_eq_of_L2 _ (rows x)

theorem rows_pair (x : τ → ι → E) (y : τ → κ → E) :
    let U := rows fun i => fluct p q (y i)
    let V := rows fun i => first p q (x i) + second p q (y i)
    ⟪U,V⟫ = ‖U‖^2 := by
  intro U V
  rw [PiLp.inner_apply,PiLp.norm_sq_eq_of_L2]
  exact sum_congr rfl fun i _ => pair p q (x i) (y i)

omit [InnerProductSpace ℝ E] in
theorem row_restrict (s : Finset τ) (x y Q : Block τ E) (hq : ∀ i ∈ s, Q i = 0) :
    (√(∑ i ∈ s, ‖x i‖^2) - √(∑ i ∈ s, ‖y i‖^2))^2 ≤ ‖x+y-Q‖^2 := by
  let a := rows (fun i : s => x i.val)
  let b := rows (fun i : s => y i.val)
  have he (v : Block τ E) :
      (∑ i ∈ s, ‖v i‖^2) = ‖rows (fun i : s => v i.val)‖^2 := by
    rw [rows_energy,← Finset.sum_attach s]
    rfl
  rw [he x,he y,sqrt_sq (norm_nonneg _),sqrt_sq (norm_nonneg _)]
  have hu : |‖a‖-‖b‖| ≤ ‖a+b‖ := by
    simpa only [norm_neg,sub_neg_eq_add] using abs_norm_sub_norm_le a (-b)
  refine (sq_le_sq.mpr (hu.trans (le_abs_self _))).trans ?_
  have hq' : a+b = rows (fun i : s => (x+y-Q) i.val) := by
    apply PiLp.ext
    intro i
    change x i.val + y i.val = x i.val + y i.val - Q i.val
    rw [hq _ i.property,sub_zero]
  rw [hq',← he,PiLp.norm_sq_eq_of_L2]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _

end Block
end Six.SyncJoin
