import Letters.CodeFano
import Letters.PackingCode
import Letters.JoinLetters
import Letters.ShortChannel
import Letters.ReferenceBound

/-! The operational region uses deterministic encoders, per-message power
constraints and the average probability that either receiver errs. -/
noncomputable section

namespace Letters.Operational

open Filter Channel Comparison Separation
open scoped Topology

variable (a b : ℝ) {P Q : ℝ}

theorem forward (hp : 0 < P) (hq : 0 < Q) (d : ℕ) :
    Averaging.region (laws a b d) P Q ⊆ region a b P Q := by
  rintro _ ⟨s,hs,hf,r,hr,rfl⟩
  have hp₁ : 0 ≤ r.pair.1 := by
    exact div_nonneg (add_nonneg hr.nonneg.s₁ hr.nonneg.t₁) (by norm_num)
  have hp₂ : 0 ≤ r.pair.2 := by
    exact div_nonneg (add_nonneg hr.nonneg.s₂ hr.nonneg.t₂) (by norm_num)
  refine ⟨hp₁,hp₂,?_⟩
  intro ε hε N
  obtain ⟨n,hn,x,y,hx,hy,hx',hy',hc⟩ :=
    Schedule.single hs hf hp hq (show 0 < ε/4 by positivity)
  have hc' := Packing.approximate_achievable x y hx hy hn hr hc (by positivity) hx' hy'
  obtain ⟨m,hm,hN,u,v,hu,hv,hr₁,hr₂,he⟩ := hc'.2.2 (ε/2) (by positivity) N
  refine ⟨m,hm,hN,u,v,hu,hv,?_,?_,he.trans (by linarith)⟩
  · exact le_trans (by linarith only [le_max_left (r.pair.1 - 2*(ε/4)) 0]) hr₁
  · exact le_trans (by linarith only [le_max_left (r.pair.2 - 2*(ε/4)) 0]) hr₂

theorem closed_forward (hp : 0 < P) (hq : 0 < Q) (d : ℕ) :
    closure (Averaging.region (laws a b d) P Q) ⊆ region a b P Q :=
  closure_minimal (forward a b hp hq d) (region_closed a b)

/-- Proposition 8. -/
theorem sum_capacity (hp : 0 < P) (hq : 0 < Q) :
    sumCapacity a b P Q = ⨆ d : ℕ, Averaging.H (laws a b d) P Q :=
  equality a b hp.le hq.le fun d _ => forward a b hp hq d

theorem value_le_capacity (hp : 0 < P) (hq : 0 < Q) (d : ℕ) :
    value (laws a b) d P Q ≤ sumCapacity a b P Q := by
  rw [sum_capacity a b hp hq]
  exact le_ciSup (lengths_bounded a b hp.le hq.le) d

theorem counterexamples {g : ℝ} (ha : a^2 = g) (hb : b^2 = g) (hg : 1/4 ≤ g) (hg1 : g < 1)
    (d : ℕ) (hd : 0 < d) :
    ∃ p q : ℝ, 0 < p ∧ 0 < q ∧
      Averaging.H (laws a b d) p q < sumCapacity a b p q := by
  obtain ⟨k,_,h⟩ := Channel.counterexamples ha hb hg hg1 d hd
  obtain ⟨n,hn,_,hlt⟩ := ((eventually_gt_atTop 0).and h).exists
  have hp : 0 < Comparison.P k n := by unfold Comparison.P; positivity
  have hq : 0 < Comparison.Q k n := by unfold Comparison.Q; positivity
  exact ⟨_,_,hp,hq,hlt.trans_le (value_le_capacity a b hp hq n)⟩

end Letters.Operational
