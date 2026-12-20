import Six.Label

/-! Mutual information of a stochastic matrix in doubled nats. -/
noncomputable section
namespace Six.Label
open Letters.Entropy
variable {ι α β : Type} [Fintype ι] [Fintype α] [Fintype β]

def avg (p : Law ι) (k : ι → Law α) : Law α where
  prob a := ∑ i, p.prob i * (k i).prob a
  nonneg a := Finset.sum_nonneg fun i _ => mul_nonneg (p.nonneg i) ((k i).nonneg a)
  total := by
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, Law.total, mul_one]

def mutualInfo (p : Law ι) (k : ι → Law α) : ℝ :=
  2 * (disc (avg p k).prob - ∑ i, p.prob i * disc (k i).prob)


theorem Split.iterated {p : Law ι} (s : Split p α) (f : ι → ℝ) :
    ∑ u, s.weight.prob u * ∑ i, (s.post u).prob i * f i =
      ∑ i, p.prob i * f i := by
  simp only [Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, s.mix]

theorem avg_comp {p : Law ι} (s : Split p α) (k : ι → Law β) :
    avg s.weight (fun u => avg (s.post u) k) = avg p k := by
  have ext {a b : Law β} (h : ∀ i, a.prob i = b.prob i) : a = b := by
    cases a
    cases b
    simp only [Law.mk.injEq]
    exact funext h
  exact ext fun b => s.iterated (fun i => (k i).prob b)

theorem mutual_chain {p : Law ι} (s : Split p α) (k : ι → Law β) :
    mutualInfo p k = mutualInfo s.weight (fun u => avg (s.post u) k) +
      ∑ u, s.weight.prob u * mutualInfo (s.post u) k := by
  unfold mutualInfo
  rw [avg_comp, ← s.iterated (fun i => disc (k i).prob)]
  simp only [mul_left_comm _ (2 : ℝ), ← Finset.mul_sum, mul_sub, Finset.sum_sub_distrib]
  ring

end Six.Label
