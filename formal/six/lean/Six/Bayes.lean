import Six.KernelInfo

/-! Bayes' formula for finite labels. The kernel and the posterior split
give the same joint masses and mutual information, even in the presence
of zero weights. A null class uses the prior as its posterior. -/

noncomputable section

namespace Six.Label

open Letters.Entropy Finset Real

variable {ι α : Type} [Fintype ι] [Fintype α]

private theorem law_eq {p q : Law ι} (h : ∀ i, p.prob i = q.prob i) : p = q := by
  cases p
  cases q
  congr 1
  exact funext h

private def posterior (p : Law ι) (k : ι → Law α) (a : α) : Law ι :=
  if h : (avg p k).prob a = 0 then p else
    { prob := fun i => p.prob i * (k i).prob a / (avg p k).prob a
      nonneg := fun i => div_nonneg (mul_nonneg (p.nonneg i) ((k i).nonneg a))
        ((avg p k).nonneg a)
      total := by
        rw [← sum_div]
        exact div_self h }

private theorem posterior_joint (p : Law ι) (k : ι → Law α) (i : ι) (a : α) :
    (avg p k).prob a * (posterior p k a).prob i = p.prob i * (k i).prob a := by
  unfold posterior
  split
  next h =>
    rw [h, zero_mul]
    refine le_antisymm (mul_nonneg (p.nonneg i) ((k i).nonneg a)) ?_
    have ht : p.prob i * (k i).prob a ≤ (avg p k).prob a :=
      single_le_sum (f := fun j => p.prob j * (k j).prob a)
        (fun j _ => mul_nonneg (p.nonneg j) ((k j).nonneg a)) (mem_univ i)
    exact ht.trans_eq h
  next h => exact mul_div_cancel₀ _ h

/-- Turn the law of the label given each input into the law of the
input given each label. -/
def reverse (p : Law ι) (k : ι → Law α) : Split p α where
  weight := avg p k
  post := posterior p k
  mix i := by
    simp_rw [posterior_joint, ← mul_sum, Law.total, mul_one]

theorem reverse_weight (p : Law ι) (k : ι → Law α) : (reverse p k).weight = avg p k := rfl

theorem reverse_joint (p : Law ι) (k : ι → Law α) (i : ι) (a : α) :
    (reverse p k).weight.prob a * ((reverse p k).post a).prob i = p.prob i * (k i).prob a :=
  posterior_joint p k i a

variable {p : Law ι}

/-- The label drawn conditionally on the input. On a zero-mass input
we use the unconditional label law. -/
def Split.forward (s : Split p α) : ι → Law α := posterior s.weight s.post

theorem Split.forward_joint (s : Split p α) (i : ι) (a : α) :
    p.prob i * (s.forward i).prob a = s.weight.prob a * (s.post a).prob i := by
  have hm : (avg s.weight s.post).prob i = p.prob i := s.mix i
  exact hm ▸ posterior_joint s.weight s.post a i

theorem Split.avg_forward (s : Split p α) : avg p s.forward = s.weight := by
  apply law_eq
  intro a
  simp only [avg, s.forward_joint, ← mul_sum, Law.total, mul_one]

/-- Joint entropy obtained by summing the entropy of each row. -/
theorem disc_joint (p : Law ι) (k : ι → Law α) :
    (∑ i, ∑ a, negMulLog (p.prob i * (k i).prob a)) =
      disc p.prob + ∑ i, p.prob i * disc (k i).prob := by
  simp only [negMulLog_mul, sum_add_distrib, ← sum_mul, ← mul_sum, Law.total,
    one_mul, disc]

theorem Split.info_of_joint (s : Split p α) (k : ι → Law α)
    (hj : ∀ i a, p.prob i * (k i).prob a = s.weight.prob a * (s.post a).prob i) :
    mutualInfo p k = s.inputInfo := by
  have hw : avg p k = s.weight := by
    apply law_eq
    intro a
    simp only [avg, hj, ← mul_sum, Law.total, mul_one]
  have he := disc_joint p k
  simp_rw [hj] at he
  rw [sum_comm, disc_joint] at he
  rw [mutualInfo, hw, Split.inputInfo]
  linarith only [he]

theorem reverse_inputInfo (p : Law ι) (k : ι → Law α) :
    (reverse p k).inputInfo = mutualInfo p k :=
  ((reverse p k).info_of_joint k fun i a => (reverse_joint p k i a).symm).symm

theorem Split.forward_info (s : Split p α) : mutualInfo p s.forward = s.inputInfo :=
  s.info_of_joint s.forward s.forward_joint

theorem Split.avg_post (s : Split p α) : avg s.weight s.post = p := law_eq s.mix

theorem Split.post_info (s : Split p α) : mutualInfo s.weight s.post = s.inputInfo := by
  rw [mutualInfo, s.avg_post, Split.inputInfo]

theorem mutualInfo_reverse (p : Law ι) (k : ι → Law α) :
    mutualInfo (avg p k) (reverse p k).post = mutualInfo p k :=
  (reverse p k).post_info.trans (reverse_inputInfo p k)

/-- Expectations of joint costs can be computed in either order. -/
theorem Split.forward_sum (s : Split p α) (f : ι → α → ℝ) :
    (∑ i, p.prob i * ∑ a, (s.forward i).prob a * f i a) =
      ∑ a, s.weight.prob a * ∑ i, (s.post a).prob i * f i a := by
  simp only [mul_sum, ← mul_assoc, s.forward_joint]
  rw [sum_comm]

theorem reverse_sum (p : Law ι) (k : ι → Law α) (f : ι → α → ℝ) :
    (∑ a, (reverse p k).weight.prob a * ∑ i, ((reverse p k).post a).prob i * f i a) =
      ∑ i, p.prob i * ∑ a, (k i).prob a * f i a := by
  simp only [mul_sum, ← mul_assoc, reverse_joint]
  rw [sum_comm]

/-- Recovering the original kernel requires positive mass only for the
particular input at which the two laws are compared. -/
theorem forward_reverse (p : Law ι) (k : ι → Law α) {i : ι} (hi : p.prob i ≠ 0) :
    (reverse p k).forward i = k i := by
  apply law_eq
  intro a
  exact mul_left_cancel₀ hi (((reverse p k).forward_joint i a).trans (reverse_joint p k i a))

theorem Split.reverse_forward_post (s : Split p α) {a : α} (ha : s.weight.prob a ≠ 0) :
    (reverse p s.forward).post a = s.post a := by
  apply law_eq
  intro i
  have he := (reverse_joint p s.forward i a).trans (s.forward_joint i a)
  rw [reverse_weight, s.avg_forward] at he
  exact mul_left_cancel₀ ha he

/-- All functions of the posterior have the same expectation after
conversion to a stochastic matrix and back, including at the boundary
of the probability simplex. -/
theorem Split.reverse_forward_sum (s : Split p α) (f : α → Law ι → ℝ) :
    (∑ a, (reverse p s.forward).weight.prob a * f a ((reverse p s.forward).post a)) =
      ∑ a, s.weight.prob a * f a (s.post a) := by
  rw [reverse_weight, s.avg_forward]
  refine sum_congr rfl fun a _ => ?_
  by_cases ha : s.weight.prob a = 0
  · rw [ha, zero_mul, zero_mul]
  · rw [s.reverse_forward_post ha]

theorem Split.reverse_forward_outputInfo {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (s : Split p α) (x : ι → E) : (reverse p s.forward).outputInfo x = s.outputInfo x := by
  unfold Split.outputInfo
  rw [s.reverse_forward_sum (fun _ q => gaussian x q.prob)]

end Six.Label
