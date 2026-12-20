import Letters.PackingChoice
import Letters.TrialBlocks
import Letters.PackingTests

/-!
# Decoding a pair of finite random codebooks

The receiver has both books and its channel output. For each desired
pair it tries every interfering common index. Only the desired pair
must be unique. For a fixed transmitted pair of messages, each trial
can be bounded separately under its own product law.
-/

noncomputable section
namespace Letters.Packing

open MeasureTheory ProbabilityTheory Channel

variable {n : ℕ} (u v : Sender n)
    {C P D R : Type} [Nonempty C] [Nonempty P]

/-- These are exactly the data visible to the receiver for one proposed
tuple. The private position of the interfering sender is never used. -/
def candidate (m : ℕ) (T : u.Book C P m × v.Book D R m) (y : Fin m → Space n)
    (k : C × P) (l : D) (r : Fin m) : Sample u v :=
  ((u.entry (T.1 r) k.1 k.2, (T.2 r l).1), y r)

def decodeSet (m : ℕ) (A : Set (Fin m → Sample u v))
    (T : u.Book C P m × v.Book D R m) (y : Fin m → Space n) : C × P :=
  decidePair (fun k l => candidate u v m T y k l ∈ A)

variable [Fintype C] [Fintype P] [Fintype D] [Fintype R]

theorem measurable_decodeSet [MeasurableSpace C] [MeasurableSpace P]
    (m : ℕ) {A : Set (Fin m → Sample u v)} (hA : MeasurableSet A) :
    Measurable (Function.uncurry (decodeSet u v (C := C) (P := P) (D := D) (R := R) m A)) := by
  classical
  let T (w : (u.Book C P m × v.Book D R m) × (Fin m → Space n)) (k : C × P) (l : D) :=
    candidate u v m w.1 w.2 k l ∈ A
  refine measurable_decidePair T ?_
  intro k l
  have hm : Measurable (fun w : (u.Book C P m × v.Book D R m) × (Fin m → Space n) =>
      candidate u v m w.1 w.2 k l) := by
    refine Measurable.of_eval fun r => ?_
    have hf : Measurable (fun b : u.Tree C P => u.entry b k.1 k.2) := measurable_of_finite _
    have hg : Measurable (fun b : v.Tree D R => (b l).1) := measurable_of_finite _
    have hb : Measurable (fun b : u.Book C P m => b r) := measurable_pi_apply r
    have hc : Measurable (fun b : v.Book D R m => b r) := measurable_pi_apply r
    have hd : Measurable (fun y : Fin m → Space n => y r) := measurable_pi_apply r
    exact (((hf.comp hb).comp (measurable_fst.comp measurable_fst)).prodMk
      ((hg.comp hc).comp (measurable_snd.comp measurable_fst))).prodMk (hd.comp measurable_snd)
  exact hA.preimage hm

/-- Error at the first receiver for any measurable acceptance region.
The rejection probability uses the true product law. False acceptance
probabilities use one of four competing product laws. -/
theorem decodeSet_error (a : ℝ) (m : ℕ) (i : C × P) (j : D × R)
    {A : Set (Fin m → Sample u v)} (hA : MeasurableSet A) (b : Bool → Bool → ℝ)
    (hb : ∀ s t, 0 < count C P D s t →
      (Measure.pi (fun _ : Fin m => wrong u v a s t)).real A ≤ b s t) :
    (u.blockLaw v C P D R m).real
      {w | decodeSet u v m A w.1 (u.word w.1.1 i + a • v.word w.1.2 j + w.2) ≠ i} ≤
      (Measure.pi (fun _ : Fin m => truth u v a)).real Aᶜ +
        ∑ s, ∑ t, (count C P D s t : ℝ) * b s t := by
  classical
  let T (w : (u.Book C P m × v.Book D R m) × (Fin m → Space n)) (k : C × P) (l : D) :=
    u.trials v a i j k l w ∈ A
  have ht := (u.trials_truth v a i j m).measureReal_preimage hA.compl.nullMeasurableSet
  rw [← ht]
  refine error_union (μ := u.blockLaw v C P D R m) T i j.1 b ?_
  intro s t hst k l hk hs ht'
  have he := (u.trials_wrong v a i j k l hk m).measureReal_preimage hA.nullMeasurableSet
  rw [hs, ht'] at he
  exact he.trans_le (hb s t hst)

section Likelihood

variable (a : ℝ) (r : Bool → Bool → ℝ) (δ : ℝ) (m : ℕ)

/-- The decoder uses all four enabled likelihood tests. -/
def decoder (T : u.Book C P m × v.Book D R m) (y : Fin m → Space n) : C × P :=
  decodeSet u v m (accept u v a r δ m) T y

theorem measurable_decoder [MeasurableSpace C] [MeasurableSpace P] :
    Measurable (Function.uncurry (decoder u v (C := C) (P := P) (D := D) (R := R) a r δ m)) :=
  measurable_decodeSet u v m (measurableSet_accept u v a r δ m)

theorem measurable_decoder_fixed [MeasurableSpace C] [MeasurableSpace P]
    (T : u.Book C P m × v.Book D R m) :
    Measurable (decoder u v a r δ m T) :=
  (measurable_decoder u v a r δ m).comp (measurable_const (a := T) |>.prodMk measurable_id)

/-- For every transmitted message pair, the error averaged over both books and noise is
at most the true rejection probability plus four packing terms. Empty
classes have zero cost and need no likelihood-ratio estimate. -/
theorem decoder_error (i : C × P) (j : D × R)
    (h : ∀ s t, 0 < count C P D s t → 0 < r s t) :
    (u.blockLaw v C P D R m).real
      {w | decoder u v a r δ m w.1 (u.word w.1.1 i + a • v.word w.1.2 j + w.2) ≠ i} ≤
      (Measure.pi (fun _ : Fin m => truth u v a)).real (accept u v a r δ m)ᶜ +
        ∑ s, ∑ t, (count C P D s t : ℝ) * Real.exp (-(m : ℝ) * (r s t + δ)) :=
  decodeSet_error u v a m i j (measurableSet_accept u v a r δ m)
    (fun s t => Real.exp (-(m : ℝ) * (r s t + δ)))
    (fun s t hst => false_accept u v a r δ m s t (h s t hst))

/-- Once the rates bound the competitor counts, all four false-positive
terms together are at most four times the exponential margin. -/
theorem decoder_error_le (i : C × P) (j : D × R)
    (h : ∀ s t, 0 < count C P D s t → 0 < r s t)
    (hc : ∀ s t, (count C P D s t : ℝ) ≤ Real.exp (m * r s t)) :
    (u.blockLaw v C P D R m).real
      {w | decoder u v a r δ m w.1 (u.word w.1.1 i + a • v.word w.1.2 j + w.2) ≠ i} ≤
      (Measure.pi (fun _ : Fin m => truth u v a)).real (accept u v a r δ m)ᶜ +
        4 * Real.exp (-(m : ℝ) * δ) :=
  (decoder_error u v a r δ m i j h).trans (add_le_add le_rfl (sum_false_le m r δ hc))

end Likelihood

end Letters.Packing
