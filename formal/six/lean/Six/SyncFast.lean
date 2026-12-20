import Six.SyncLow
import Six.SyncHigh

/-! The fast rate of the separately observed high block. Integrate the
row differential inequalities with their individual forcing terms before
summing. The resulting constant does not depend on either block size. -/

noncomputable section
namespace Six.SyncGradient
open Letters.Entropy Finset Real MeasureTheory Six.SyncSeparation Six.SyncWeighted
open scoped RealInnerProductSpace

variable {ι κ E : Type*} [Fintype ι] [Fintype κ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (e : OrthonormalBasis κ ℝ E) (p : Law ι) (x : ι → E)

theorem cross_le_scaled (l u : Finset κ) (Q : κ → ℝ) (hQ : ∀ j ∈ l, 1 ≤ Q j) :
    (∑ i ∈ u, ∑ j ∈ l, C e p x i j ^ 2) ≤
      ∑ j ∈ l, Q j * ∑ i ∈ u, C e p x j i ^ 2 := by
  rw [sum_comm]
  refine sum_le_sum fun j hj => le_trans ?_
    (le_mul_of_one_le_left (sum_nonneg fun _ _ => sq_nonneg _) (hQ j hj))
  refine le_of_eq (sum_congr rfl fun i _ => ?_)
  have hh : C e p x i j = C e p x j i := by
    unfold C
    exact sum_congr rfl fun a _ => by rw [mul_comm (inner ℝ (e i) (x a))]
  rw [hh]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (T : ℝ → κ → ℝ) (u : Finset κ)

def fast (w : ℝ) := ∑ i ∈ u, e_sq e p x (T w) i

omit [BorelSpace E] in
theorem fast_nonneg (w : ℝ) : 0 ≤ fast e p x T u w :=
  sum_nonneg fun _ _ => sum_nonneg fun a _ =>
    mul_nonneg (p.nonneg a) (integral_nonneg fun _ => sq_nonneg _)

private theorem fast_one (i : κ) {ν : ℝ → κ → ℝ} {K b : ℝ} (hb : 0 ≤ b) (hK : 0 ≤ K)
    (hd : ∀ w ∈ J, ∀ j, HasDerivAt (fun v => T v j) (ν w j * T w j) w)
    (ht : ∀ w ∈ J, ∀ j, 0 < T w j)
    (hv : ∀ j, ContinuousOn (fun w => ν w j) J)
    (hr : ∀ w ∈ J, deriv (fun v => e_sq e p x (T v) i) w ≤ -(9/10)*e_sq e p x (T w) i +
      K*(b + (∫ v in J, η e p x (T v) i) + η e p x (T w) i)) :
    ∀ a ∈ J, ∀ t ∈ J, a < t →
      e_sq e p x (T t) i ≤ exp (-(9/10)*(t-a))*e_sq e p x (T a) i +
        K*(volume.real J + 1)*(b + ∫ v in J, η e p x (T v) i) := by
  have hc : IsCompact J := isCompact_Icc
  have hη := integrableOn_η e p x i hc hd ht
  have hi : IntegrableOn (fun _ : ℝ => b + ∫ v in J, η e p x (T v) i) J :=
    integrableOn_const hc.measure_lt_top.ne
  have h₀ : 0 ≤ ∫ v in J, η e p x (T v) i := integral_nonneg fun v => η_nonneg e p x (T v) i
  refine fast_of_derivative (b := fun w => e_sq e p x (T w) i)
    (fun w hw => (gradient e p x i (hd w hw) (ht w hw)).differentiableAt.hasDerivAt)
    (integrableOn_deriv e p x i hc hd ht hv) hr
    (fun w _ => mul_nonneg hK (add_nonneg (add_nonneg hb h₀) (η_nonneg e p x (T w) i)))
    ((hi.add hη).const_mul _) ?_
  rw [integral_const_mul, integral_add hi hη, setIntegral_const, smul_eq_mul]
  linarith only [mul_nonneg hK hb]

/-- The synchronized high-block profile has the fast exponential rate.
The cross-block budget U can be taken in physical units by
`cross_le_scaled`, and H may include all rows. -/
theorem fast_decay [DecidableEq κ] (ν : ℝ → κ → ℝ) (l : Finset κ)
    {σ S M ε ρ m U H N : ℝ} (hx : ∑ a, p.prob a • x a = 0)
    (hlu : Disjoint l u) (hall : l ∪ u = univ)
    (hσ : 0 < σ) (hσ1 : σ ≤ 1) (hS0 : 0 ≤ S) (hM : 0 ≤ M) (hC : CovLe e p x univ M)
    (hρ : 0 < ρ) (hc : ∀ i ∈ u, ρ ≤ C e p x i i)
    (hdiag : ∀ i ∈ u, ∀ j ∈ u, j ≠ i → C e p x i j = 0)
    (he : 0 < ε) (he1 : ε ≤ 1/10) (hm : 0 ≤ m) (hm2 : m ≤ 2)
    (hd : ∀ w ∈ J, ∀ j, HasDerivAt (fun v => T v j) (ν w j * T w j) w)
    (hs : ∀ w ∈ J, ∀ j, σ ≤ T w j) (hS : ∀ w ∈ J, ∀ j, T w j ≤ S)
    (hn : ∀ w ∈ J, ∀ j, m ≤ ν w j)
    (hdj : ∀ w ∈ J, ∀ j, 2*m-ν w j ∈ Set.Icc (1-ε) (1+ε))
    (hv : ∀ j, ContinuousOn (fun w => ν w j) J)
    (hcross : (∑ i ∈ u, ∑ j ∈ l, C e p x i j ^ 2) ≤ U)
    (hη : (∑ i ∈ u, ∫ w in J, η e p x (T w) i) ≤ H)
    (hN : highCost σ S M ε ρ * (volume.real J + 1) * (U+H) ≤ N) :
    ∀ a ∈ J, ∀ t ∈ J, a < t →
      fast e p x T u t ≤ exp (-(9/10)*(t-a)) * fast e p x T u a + N := by
  intro a ha t ht hat
  have hK := highCost_nonneg hσ hS0 hM hρ he (by linarith only [he1])
  have hp (w : ℝ) (hw : w ∈ J) (j : κ) := hσ.trans_le (hs w hw j)
  have h := sum_le_sum (s := u) fun i hi =>
    fast_one e p x T i (b := ∑ j ∈ l, C e p x i j ^ 2)
      (sum_nonneg fun _ _ => sq_nonneg _) hK hd hp hv
      (high_row e p x T ν i l u hx hi hlu hall hσ hσ1 hM hC hρ (hc i hi)
        (hdiag i hi) he he1 hm hm2 hd hs hS hn hdj hv) a ha t ht hat
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_add_distrib] at h
  exact h.trans (add_le_add le_rfl ((mul_le_mul_of_nonneg_left (add_le_add hcross hη)
    (mul_nonneg hK (add_nonneg measureReal_nonneg zero_le_one))).trans hN))

end Six.SyncGradient
