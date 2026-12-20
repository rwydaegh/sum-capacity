import Letters.Channel
import Letters.Admission

/-! Public time sharing for the three phases. A state records the phase
and the state within it, so the marked phase can have a continuous list law.
All eight bounds are averaged before a rate split is chosen. -/

noncomputable section

namespace Letters.Channel

open MeasureTheory Averaging Admission Phases Filter Comparison

/-- The three masses in the order reference, reversed, marked. -/
structure Shares (θ v : ℝ) : Prop where
  base : 0 ≤ 1 - (1 + v) * θ
  rev : 0 ≤ θ
  marked : 0 ≤ v * θ

namespace Shares

variable {θ v : ℝ}

private theorem embL {α β : Type} [MeasurableSpace α] [MeasurableSpace β] :
    MeasurableEmbedding (@Sum.inl α β) :=
  ⟨Sum.inl_injective, measurable_inl, fun _ hs => hs.inl_image⟩

private theorem embR {α β : Type} [MeasurableSpace α] [MeasurableSpace β] :
    MeasurableEmbedding (@Sum.inr α β) :=
  ⟨Sum.inr_injective, measurable_inr, fun _ hs => hs.inr_image⟩

variable (s t u : Scheme.{0})

private def publicLaw (θ v : ℝ) : Measure (s.Ω ⊕ t.Ω ⊕ u.Ω) :=
  ENNReal.ofReal (1 - (1 + v) * θ) • s.μ.map Sum.inl +
    ENNReal.ofReal θ • t.μ.map (Sum.inr ∘ Sum.inl) +
    ENNReal.ofReal (v * θ) • u.μ.map (Sum.inr ∘ Sum.inr)

private theorem prob (h : Shares θ v) : IsProbabilityMeasure (publicLaw s t u θ v) := by
  constructor
  simp only [publicLaw, add_apply, smul_apply, smul_eq_mul,
    embL.map_apply, (embR.comp embL).map_apply, (embR.comp embR).map_apply,
    Set.preimage_univ, measure_univ, mul_one]
  rw [← ENNReal.ofReal_add h.base h.rev,
    ← ENNReal.ofReal_add (add_nonneg h.base h.rev) h.marked, mass_sum, ENNReal.ofReal_one]

private theorem integrable {f : s.Ω ⊕ t.Ω ⊕ u.Ω → ℝ}
    (hs : Integrable (fun x => f (.inl x)) s.μ)
    (ht : Integrable (fun x => f (.inr (.inl x))) t.μ)
    (hu : Integrable (fun x => f (.inr (.inr x))) u.μ) :
    Integrable f (publicLaw s t u θ v) := by
  apply Integrable.add_measure
  · apply Integrable.add_measure
    · exact (embL.integrable_map_iff.mpr hs).smul_measure ENNReal.ofReal_ne_top
    · exact ((embR.comp embL).integrable_map_iff.mpr ht).smul_measure ENNReal.ofReal_ne_top
  · exact ((embR.comp embR).integrable_map_iff.mpr hu).smul_measure ENNReal.ofReal_ne_top

private theorem integral (h : Shares θ v) {f : s.Ω ⊕ t.Ω ⊕ u.Ω → ℝ}
    (hf : Integrable f (publicLaw s t u θ v)) :
    (∫ x, f x ∂publicLaw s t u θ v) =
      mix θ v (∫ x, f (.inl x) ∂s.μ) (∫ x, f (.inr (.inl x)) ∂t.μ)
        (∫ x, f (.inr (.inr x)) ∂u.μ) := by
  unfold publicLaw at hf ⊢
  obtain ⟨hst, hu⟩ := integrable_add_measure.mp hf
  rw [integral_add_measure hst hu,
    integral_add_measure hst.left_of_add_measure hst.right_of_add_measure]
  simp only [integral_smul_measure, ENNReal.toReal_ofReal h.base,
    ENNReal.toReal_ofReal h.rev, ENNReal.toReal_ofReal h.marked, smul_eq_mul,
    embL.integral_map, (embR.comp embL).integral_map, (embR.comp embR).integral_map,
    Function.comp_apply, mix]

/-- The disjoint union keeps both input powers and all label laws in each phase. -/
def scheme (h : Shares θ v) : Scheme.{0} where
  Ω := s.Ω ⊕ t.Ω ⊕ u.Ω
  μ := publicLaw s t u θ v
  prob := prob s t u h
  x := Sum.elim s.x (Sum.elim t.x u.x)
  p := Sum.elim s.p (Sum.elim t.p u.p)
  q := Sum.elim s.q (Sum.elim t.q u.q)
  int_p := integrable s t u s.int_p t.int_p u.int_p
  int_q := integrable s t u s.int_q t.int_q u.int_q
  int_a₁ := integrable s t u s.int_a₁ t.int_a₁ u.int_a₁
  int_b₁ := integrable s t u s.int_b₁ t.int_b₁ u.int_b₁
  int_c₁ := integrable s t u s.int_c₁ t.int_c₁ u.int_c₁
  int_d₁ := integrable s t u s.int_d₁ t.int_d₁ u.int_d₁
  int_a₂ := integrable s t u s.int_a₂ t.int_a₂ u.int_a₂
  int_b₂ := integrable s t u s.int_b₂ t.int_b₂ u.int_b₂
  int_c₂ := integrable s t u s.int_c₂ t.int_c₂ u.int_c₂
  int_d₂ := integrable s t u s.int_d₂ t.int_d₂ u.int_d₂

variable {s t u}

theorem mem (h : Shares θ v) {a b : ℝ} {d : ℕ}
    (hs : s ∈ laws a b d) (ht : t ∈ laws a b d) (hu : u ∈ laws a b d) :
    h.scheme s t u ∈ laws a b d := by
  simp only [laws, Set.mem_ofPred_eq, scheme, publicLaw, ae_add_measure_iff]
  refine ⟨⟨Measure.ae_smul_measure ?_ _, Measure.ae_smul_measure ?_ _⟩,
    Measure.ae_smul_measure ?_ _⟩
  · exact embL.ae_map_iff.mpr hs
  · exact (embR.comp embL).ae_map_iff.mpr ht
  · exact (embR.comp embR).ae_map_iff.mpr hu

theorem average_eq (h : Shares θ v) (s t u : Scheme.{0}) :
    average (h.scheme s t u) = Rows.blend θ v (average s) (average t) (average u) := by
  unfold Averaging.average Rows.blend
  congr 1
  · exact integral s t u h (h.scheme s t u).int_a₁
  · exact integral s t u h (h.scheme s t u).int_b₁
  · exact integral s t u h (h.scheme s t u).int_c₁
  · exact integral s t u h (h.scheme s t u).int_d₁
  · exact integral s t u h (h.scheme s t u).int_a₂
  · exact integral s t u h (h.scheme s t u).int_b₂
  · exact integral s t u h (h.scheme s t u).int_c₂
  · exact integral s t u h (h.scheme s t u).int_d₂

theorem mono (h : Shares θ v) {x y z X Y Z : ℝ} (hx : x ≤ X) (hy : y ≤ Y) (hz : z ≤ Z) :
    mix θ v x y z ≤ mix θ v X Y Z :=
  add_le_add (add_le_add (mul_le_mul_of_nonneg_left hx h.base)
    (mul_le_mul_of_nonneg_left hy h.rev)) (mul_le_mul_of_nonneg_left hz h.marked)

theorem covers (h : Shares θ v) {x y z : Rows} (hs : Covers (average s) x)
    (ht : Covers (average t) y) (hu : Covers (average u) z) :
    Covers (average (h.scheme s t u)) (Rows.blend θ v x y z) := by
  rw [h.average_eq]
  exact ⟨h.mono hs.a₁ ht.a₁ hu.a₁, h.mono hs.b₁ ht.b₁ hu.b₁,
    h.mono hs.c₁ ht.c₁ hu.c₁, h.mono hs.d₁ ht.d₁ hu.d₁,
    h.mono hs.a₂ ht.a₂ hu.a₂, h.mono hs.b₂ ht.b₂ hu.b₂,
    h.mono hs.c₂ ht.c₂ hu.c₂, h.mono hs.d₂ ht.d₂ hu.d₂⟩

theorem feasible (h : Shares θ v) {p q : ℝ}
    (hs : Feasible s p q) (ht : Feasible t p q) (hu : Feasible u p q) :
    Feasible (h.scheme s t u) p q := by
  have hc (z : ℝ) : mix θ v z z z = z := by
    rw [mix, ← add_mul, ← add_mul, mass_sum, one_mul]
  exact ⟨(integral s t u h (h.scheme s t u).int_p).trans_le
      ((h.mono hs.1 ht.1 hu.1).trans_eq (hc p)),
    (integral s t u h (h.scheme s t u).int_q).trans_le
      ((h.mono hs.2 ht.2 hu.2).trans_eq (hc q))⟩

end Shares

/-- For the explicit rows the balancing formula gives legal masses at
every sufficiently large length. -/
theorem eventually_shares {g : ℝ} {k : ℕ} (hg : 0 < g) (hg1 : g < 1) (hk : 3 ≤ k) :
    ∀ᶠ n in atTop, Shares (MarkedPhase.data g k (MarkedRows.row g k) n).θ
      (MarkedPhase.data g k (MarkedRows.row g k) n).v := by
  let d := MarkedPhase.data g k (MarkedRows.row g k)
  have h := LongLetter.inputs hk hg hg1 (MarkedRows.valid hg hg1 hk)
  obtain ⟨_, _, _, _, _, hbal⟩ := weight_limits (fun n => (d n).N)
    (fun n => (d n).r) (fun n => (d n).base.t) (fun n => (d n).rev.t)
    (fun n => (d n).marked.t) (fun n => (d n).rev.z) (fun n => (d n).marked.z)
    h.ha h.hL h.size h.marks h.t₀ h.tR h.zR h.zE h.tE
  filter_upwards [hbal] with n hn
  exact ⟨hn.2.2.1.le, hn.1.le, hn.2.1.le⟩

private theorem from_scalar {a b p q : ℝ} {d : ℕ} {r : Rows} (hd : 0 < d)
    (h : ∃ x y : Input 1, x.power = p ∧ y.power = q ∧ rows a b x y = r) :
    ∃ s ∈ laws a b d, Feasible s p q ∧ Covers (average s) r := by
  obtain ⟨x, y, hx, hy, hr⟩ := h
  refine ⟨_, single_mem a b x y Nat.one_pos hd,
    (single_feasible ..).mpr ⟨hx.le, hy.le⟩, ?_⟩
  rw [single_average, hr]
  exact ⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩

/-- Scalar Gaussian phases suffice even when the marked state uses the
whole length budget. Only the marked phase may use a smaller row bound. -/
theorem admits_of_phases {a b g : ℝ} (hg : 0 < g) (hg1 : g < 1)
    (hbase : ∀ p q : ℝ, 0 < p → 0 < q → ∃ x y : Input 1,
      x.power = p ∧ y.power = q ∧ rows a b x y = GaussianRows.base g p q)
    (hrev : ∀ p q : ℝ, 0 < p → 0 < q → ∃ x y : Input 1,
      x.power = p ∧ y.power = q ∧ rows a b x y = GaussianRows.rev g p q)
    (hmarked : ∀ᶠ k in atTop, ∀ᶠ n in atTop,
      ∃ s ∈ laws a b n, Feasible s (P k n) (Q k n) ∧
        Covers (average s) (MarkedRows.row g k n)) :
    Admits (laws a b) g := by
  filter_upwards [hmarked, eventually_ge_atTop 3] with k hm hk
  filter_upwards [hm, eventually_shares hg hg1 hk, eventually_gt_atTop 0] with n he h hn
  have hp : 0 < P k n := by unfold P; positivity
  have hq : 0 < Q k n := by unfold Q; positivity
  obtain ⟨s, hs, hps, hcs⟩ := from_scalar hn (hbase _ _ hp hq)
  obtain ⟨t, ht, hpt, hct⟩ := from_scalar hn (hrev _ _ hp hq)
  obtain ⟨u, hu, hpu, hcu⟩ := he
  exact ⟨bddAbove a b n _ _, _, h.mem hs ht hu, h.feasible hps hpt hpu,
    h.covers hcs hct hcu⟩

end Letters.Channel
