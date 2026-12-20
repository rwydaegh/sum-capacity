import Six.FarWords
import Six.CoarseWord
import Six.FineCorrelation

/-! Construction of all the labels in the high-power bound. -/
noncomputable section
namespace Six.Euler
open Label Real

variable {n : ℕ} {a b g P q R : ℝ} {u v : Word n}

theorem exists_descriptions (u : Word n) (hq : 0 < q) :
    ∃ s : Descriptions u, Affordable s ∧ ∀ i, Sharp (u.fiber s.fine i) q := by
  obtain ⟨α, _, p, ho, _, hn⟩ := exists_optimal u.X 4 u.p
  obtain ⟨t, ht, he, hc⟩ := u.exists_far_coarse p ho
  refine ⟨⟨α,p,t⟩, ⟨p.outputInfo_le_inputInfo _,ht,hc,he⟩, ?_⟩
  intro i s hs hs'
  exact Heat.fine_correlation (u.fiber p i).p (u.fiber p i).X hq.le hs hs'
    (u.fiber p i).centered (NoGain.translate (hn i) (u.μ p i))

/-- The information retained about the interfering label after the
direct word is supplied to the receiver. -/
def PairInfo (n : ℕ) : Prop :=
  ∀ (u v : Word n) {α β : Type} [Fintype α] [Fintype β]
    (s : Split u.p α) (t : Split v.p β) {a g q : ℝ}, a^2 = g → 0 < g → 0 ≤ q →
    (u.join v a).H g ≤ n*log (A g q) + (u.err s q + g*v.err t q)/A g q -
      u.pairD v s t a g q + s.inputInfo + t.outputInfo v.X

def SingleInfo (n : ℕ) : Prop :=
  ∀ (u v : Word n) {α : Type} [Fintype α] (s : Split u.p α) {a g q B : ℝ},
    a^2 = g → 0 < g → 0 < B → g*v.energy ≤ n*(B-q-g) →
    (u.join v a).H g ≤ n*log B + u.err s q/B + s.inputInfo

theorem far_bounds (h : Far g P q) (ha : a^2 = g)
    (hu : u.energy ≤ n*(g*P)) (hv : v.energy ≤ n*(g*P))
    (s : Descriptions u) (t : Descriptions v)
    (hpair : PairInfo n) (hsingle : SingleInfo n) :
    Bounds g P q a u v (farRow s t a g P q) (farRow t s b g P q) := by
  have hq := h.pos
  refine ⟨u.H_join_le v ha h.hg h.hP hu hv, ?_, ?_, ?_⟩
  · simp only [farRow]
    rw [u.H_own s.fine (by positivity : 0 < 1+q)]
    ring
  · have hh := hpair u v s.fine t.coarse ha h.hg hq.le
    rw [err_change t.fine t.coarse q, mul_add, ← add_assoc] at hh
    exact hh.trans (add_le_add le_rfl (t.coarse.outputInfo_le_inputInfo _))
  · have hh := hsingle u v s.coarse ha h.hg (B_pos h.hg h.hP hq)
      (scaled_energy h.hg hv q)
    rw [err_change s.fine s.coarse q, add_div] at hh
    simp only [farRow]
    linarith only [hh]

theorem H_single_of {α : Type} [Fintype α] (s : Split u.p α) {K : ℝ}
    (ha : a^2 = g) (hg : 0 < g) (hK : 0 < K) (he : g*v.energy ≤ n*(K-q-g))
    (hd : (u.join v a).H g ≤
      (∑ i, s.weight.prob i * ((u.fiber s i).join v a).H g) + s.inputInfo) :
    (u.join v a).H g ≤ n*log K + u.err s q/K + s.inputInfo := by
  have hh (i : α) : ((u.fiber s i).join v a).H g ≤
      n*log K + ((u.fiber s i).energy - n*q)/K := by
    refine (Word.H_affine _ hg hK).trans ?_
    rw [Word.energy_join, ha]
    field_simp
    linarith only [he]
  refine hd.trans (add_le_add ?_ le_rfl)
  refine (Finset.sum_le_sum (fun i _ =>
    mul_le_mul_of_nonneg_left (hh i) (s.weight.nonneg i))).trans_eq ?_
  simp only [mul_add,mul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    ← mul_div_assoc,← Finset.sum_div,← Finset.sum_mul,s.weight.total,one_mul,Word.err]

theorem far_capacity_of (h : Far g P q) (hm : Match g P q R)
    (ha : a^2 = g) (hb : b^2 = g)
    (hpair : ∀ n : ℕ, PairInfo n) (hsingle : ∀ n : ℕ, SingleInfo n) :
    Letters.Operational.sumCapacity a b P P ≤ R := by
  apply capacity_of_total ha hb h.hg h.hP h.hP
  intro n _ u v hu hv
  obtain ⟨s,hs,hj⟩ := exists_descriptions u h.pos
  obtain ⟨t,ht,hk⟩ := exists_descriptions v h.pos
  exact far_total h hm (far_bounds h ha hu hv s t (hpair n) (hsingle n))
    (far_bounds h hb hv hu t s (hpair n) (hsingle n))
    (coarse_comparison h ha hs ht hj) (coarse_comparison h hb ht hs hk)

theorem far_upper_of (hg : 0 < g) (hg' : g ≤ 1/8192) (hP : 0 ≤ P) (hM : 4097 ≤ g^2*P)
    (ha : a^2 = g) (hb : b^2 = g)
    (hpair : ∀ n : ℕ, PairInfo n) (hsingle : ∀ n : ℕ, SingleInfo n) :
    Letters.Operational.sumCapacity a b P P ≤
      if P ≤ star g then fifth g P else sixth g P := by
  split
  · next h =>
      have hf := far_fifth hg hP hM h
      exact far_capacity_of hf (fifth_match hg hP hf.pos) ha hb hpair hsingle
  · next h =>
      exact far_capacity_of (far_sixth hg hg' hP (le_of_not_ge h))
        (sixth_match hg hP) ha hb hpair hsingle

end Six.Euler
