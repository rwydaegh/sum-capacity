import Letters.MarkedRows

/-! A law can give larger bounds than the constructed rows. In particular,
the second receiver can ignore the first common message when bounding b₂. -/

noncomputable section

namespace Letters.Admission
open Filter Comparison Price Separation Averaging MarkedRows MarkedPhase

structure Covers (y x : Rows) : Prop where
  a₁ : x.a₁ ≤ y.a₁
  b₁ : x.b₁ ≤ y.b₁
  c₁ : x.c₁ ≤ y.c₁
  d₁ : x.d₁ ≤ y.d₁
  a₂ : x.a₂ ≤ y.a₂
  b₂ : x.b₂ ≤ y.b₂
  c₂ : x.c₂ ≤ y.c₂
  d₂ : x.d₂ ≤ y.d₂

theorem transfer {x y : Rows} {r : Rates} (hc : Covers y x) (h : x.Allows r) : y.Allows r :=
  ⟨h.nonneg, h.a₁.trans hc.a₁, h.b₁.trans hc.b₁, h.c₁.trans hc.c₁, h.d₁.trans hc.d₁,
    h.a₂.trans hc.a₂, h.b₂.trans hc.b₂, h.c₂.trans hc.c₂, h.d₂.trans hc.d₂⟩

/-- Only finite channel statements occur inside the two eventual quantifiers.
There is no assumed estimate on the rate, the split, or the three sum bounds. -/
def Admits (laws : Family) (g : ℝ) : Prop :=
  ∀ᶠ k in atTop, ∀ᶠ n in atTop,
    BddAbove (sums (laws n) (P k n) (Q k n)) ∧
      ∃ s ∈ laws n, Feasible s (P k n) (Q k n) ∧
        Covers (average s) (data g k (row g k) n).rows

variable {g : ℝ} {laws : Family}

theorem long_estimate (hg : 0 < g) (hg1 : g < 1) (ha : Admits laws g) :
    LongEstimate (value laws) g := by
  filter_upwards [ha, eventually_ge_atTop 3] with k h hk
  intro ε hε
  filter_upwards [h, achievable_rows hg hg1 hk ε hε] with n hn hw
  obtain ⟨hb,s,hs,hp,hc⟩ := hn
  obtain ⟨r,hr,hu⟩ := hw
  have hsum : r.sum ≤ value laws n (P k n) (Q k n) := by
    apply le_csSup hb
    refine ⟨r.pair, subset_closure ?_, r.pair_sum⟩
    exact ⟨s,hs,hp,r,transfer hc hr,rfl⟩
  have heq : A g/4 + α g*m₀ g*(1+L g*β k) =
      C g - α g*m₀ g*L g/((k : ℝ)-1) := by unfold C β; ring
  rw [heq] at hu
  exact (mul_le_mul_of_nonneg_left (sub_le_sub_left hsum (U g k n))
    (show 0 ≤ P k n by unfold P; positivity)).trans hu

theorem gap (hg : 0 < g) (hg1 : g < 1) (ha : Admits laws g) (hs : ShortInputs laws g) :
    ∀ᶠ k : ℕ in atTop, ∀ j : ℕ, 0 < j → 128*j ≤ k →
      lower (fun n => P k n *
        (value laws n (P k n) (Q k n) - value laws j (P k n) (Q k n))) (gain g / k) :=
  quantitative hg hg1 (long_estimate hg hg1 ha) (upper_rate hg hg1 hs)

theorem no_bound (hg : 0 < g) (hg1 : g < 1) (ha : Admits laws g)
    (hs : ShortInputs laws g) (d : ℕ) (hd : 0 < d) :
    ∃ k : ℕ, 128*d ≤ k ∧ ∀ᶠ n in atTop, d < n ∧
      value laws d (P k n) (Q k n) < value laws n (P k n) (Q k n) :=
  no_fixed_limit hg hg1 (long_estimate hg hg1 ha) (upper_rate hg hg1 hs) d hd

end Letters.Admission
