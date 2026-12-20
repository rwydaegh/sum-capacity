import Letters.MessageCounts

/-!
# Decoding with a nonunique interfering index

The receiver accepts a desired pair if any proposed interfering common
index passes all tests. Several witnesses for the same pair are harmless.
On ambiguity or failure the decoder returns a fixed default pair.
-/

noncomputable section
namespace Letters.Packing

open MeasureTheory Finset
open scoped Classical

section Decision

variable {I D Ω : Type*} [Nonempty I]

private def readTable (b : I → D → Bool) : I :=
  if h : ∃! i, ∃ d, b i d = true then h.exists.choose else Classical.choice inferInstance

/-- Decide only the desired message. Each true entry in the table
represents a candidate passing all active tests. -/
def decidePair (T : I → D → Prop) : I :=
  readTable (fun i d => if T i d then true else false)

theorem decidePair_correct (T : I → D → Prop) (i : I) (d : D)
    (hi : T i d) (hu : ∀ k l, T k l → k = i) : decidePair T = i := by
  have he : ∃! k, ∃ l, (if T k l then true else false) = true := by
    refine ⟨i, ⟨d, by simp [hi]⟩, ?_⟩
    rintro k ⟨l, hl⟩
    exact hu k l (by simpa using hl)
  unfold decidePair readTable
  rw [dite_eq_left he]
  obtain ⟨l, hl⟩ := he.exists.choose_spec
  exact hu _ l (by simpa using hl)

/-- Measurability follows by factoring through the finite Boolean table. -/
theorem measurable_decidePair [Finite I] [Finite D] [MeasurableSpace I] [MeasurableSpace Ω]
    (T : Ω → I → D → Prop) (ht : ∀ i d, MeasurableSet {w | T w i d}) :
    Measurable (fun w => decidePair (T w)) := by
  have hm : Measurable (fun w i d => if T w i d then true else false) :=
    Measurable.of_eval fun i => Measurable.of_eval fun d =>
      Measurable.ite (ht i d) measurable_const measurable_const
  exact (measurable_of_finite readTable).comp hm

end Decision

variable {C P D : Type} [Fintype C] [Fintype P] [Fintype D]

/-- Classify a competitor by agreement of each proposed common index
with its transmitted value. The private index is unrestricted if the
desired common index changes. -/
def competitors (i : C × P) (d : D) (s t : Bool) : Finset ((C × P) × D) :=
  (if s then {i.1} ×ˢ univ.erase i.2 else univ.erase i.1 ×ˢ univ) ×ˢ
    (if t then {d} else univ.erase d)

theorem card_competitors (i : C × P) (d : D) (s t : Bool) :
    (competitors i d s t).card = count C P D s t := by
  cases s <;> cases t <;>
    simp [competitors, count, card_product, card_erase_of_mem]

theorem mem_competitors [DecidableEq C] [DecidableEq D]
    (i k : C × P) (d l : D) (s t : Bool) :
    (k, l) ∈ competitors i d s t ↔
      k ≠ i ∧ decide (k.1 = i.1) = s ∧ decide (l = d) = t := by
  cases s <;> cases t <;>
    simp [competitors, Prod.ext_iff] <;> tauto

section Error

variable [DecidableEq C] [DecidableEq D]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

private def competing (T : Ω → C × P → D → Prop) (i : C × P) (d : D) (s t : Bool) : Set Ω :=
  ⋃ q ∈ competitors i d s t, {w | T w q.1 q.2}

private theorem competing_le (T : Ω → C × P → D → Prop) (i : C × P) (d : D) (s t : Bool)
    (b : ℝ) (h : 0 < count C P D s t → ∀ k l, k ≠ i →
      decide (k.1 = i.1) = s → decide (l = d) = t → μ.real {w | T w k l} ≤ b) :
    μ.real (competing T i d s t) ≤ (count C P D s t : ℝ) * b := by
  let K := competitors i d s t
  calc
    _ ≤ ∑ q ∈ K, μ.real {w | T w q.1 q.2} := measureReal_biUnion_finset_le K _
    _ ≤ ∑ _q ∈ K, b := by
      refine Finset.sum_le_sum ?_
      rintro ⟨k, l⟩ hkl
      have hp : 0 < count C P D s t :=
        (card_pos.mpr ⟨_, hkl⟩).trans_eq (card_competitors i d s t)
      obtain ⟨hne, hs, ht⟩ := (mem_competitors i k d l s t).mp hkl
      exact h hp k l hne hs ht
    _ = _ := by rw [sum_const, nsmul_eq_mul, show K.card = _ from card_competitors i d s t]

/-- Fixed-message union bound. There is no independence requirement
between the rejection event and the events for distinct competitors.
The bound on a class of false positives is only needed if the class
contains at least one candidate. -/
theorem error_union [IsFiniteMeasure μ] [Nonempty C] [Nonempty P]
    (T : Ω → C × P → D → Prop) (i : C × P) (d : D) (b : Bool → Bool → ℝ)
    (h : ∀ s t, 0 < count C P D s t → ∀ k l, k ≠ i →
      decide (k.1 = i.1) = s → decide (l = d) = t → μ.real {w | T w k l} ≤ b s t) :
    μ.real {w | decidePair (T w) ≠ i} ≤
      μ.real {w | T w i d}ᶜ + ∑ s, ∑ t, (count C P D s t : ℝ) * b s t := by
  have he : {w | decidePair (T w) ≠ i} ⊆
      {w | T w i d}ᶜ ∪ ⋃ s, ⋃ t, competing T i d s t := by
    intro w hw
    by_cases hi : T w i d
    · refine Or.inr ?_
      by_contra hb
      refine hw (decidePair_correct _ i d hi ?_)
      intro k l hkl
      by_contra hk
      apply hb
      refine Set.mem_iUnion.mpr ⟨decide (k.1 = i.1), Set.mem_iUnion.mpr ⟨decide (l = d), ?_⟩⟩
      exact Set.mem_iUnion₂.mpr ⟨(k, l), (mem_competitors i k d l _ _).mpr ⟨hk, rfl, rfl⟩, hkl⟩
    · exact Or.inl hi
  refine (measureReal_mono he).trans ((measureReal_union_le _ _).trans (add_le_add le_rfl ?_))
  refine (measureReal_iUnion_fintype_le _).trans (Finset.sum_le_sum fun s _ => ?_)
  exact (measureReal_iUnion_fintype_le _).trans
    (Finset.sum_le_sum fun t _ => competing_le T i d s t _ (h s t))

end Error

end Letters.Packing
