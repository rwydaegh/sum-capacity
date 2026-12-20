import Letters.TrialBooks
import Letters.Flatten
import Letters.Operational
import Mathlib.MeasureTheory.Integral.Average

/-! Select deterministic books from the random experiment. The receiver
continues to use its original decoder after every word exceeding its
power budget has been replaced by zero. -/
noncomputable section

namespace Letters.Operational

open MeasureTheory ProbabilityTheory Channel

section Averaging

variable {Ω M Y : Type} [MeasurableSpace Ω] [MeasurableSpace M] [MeasurableSpace Y]
    [Finite Ω] [MeasurableSingletonClass Ω] [Finite M] [MeasurableSingletonClass M]
    (μ : Measure Ω) (ν : Measure M) (γ : Measure Y)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure γ]

private theorem sections (E : Ω → Set Y) (hE : ∀ w, MeasurableSet (E w)) :
    (μ.prod γ).real {w | w.2 ∈ E w.1} = ∫ w, γ.real (E w) ∂μ := by
  let S : Set (Ω × Y) := {w | w.2 ∈ E w.1}
  have hm : MeasurableSet S := by
    have h : S = ⋃ w, ({w} : Set Ω) ×ˢ E w := by ext; simp [S]
    rw [h]
    exact MeasurableSet.iUnion fun w => (measurableSet_singleton w).prod (hE w)
  have hi : Integrable (S.indicator (1 : Ω × Y → ℝ)) (μ.prod γ) :=
    (integrable_const (1 : ℝ)).indicator hm
  rw [← integral_indicator_one hm, integral_prod _ hi]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  dsimp only
  rw [← integral_indicator_one (hE w)]
  exact integral_congr_ae (ae_of_all _ fun y => by
    by_cases h : y ∈ E w <;> simp [S, h])

private theorem average_bound (f : Ω → M → ℝ) {r : ℝ}
    (h : ∀ i, (∫ w, f w i ∂μ) ≤ r) :
    (∫ w, ∫ i, f w i ∂ν ∂μ) ≤ r := by
  rw [integral_integral_swap (show Integrable (Function.uncurry f) (μ.prod ν)
    from Integrable.of_finite)]
  refine (integral_mono Integrable.of_finite (integrable_const r) h).trans_eq ?_
  rw [integral_const, probReal_univ, one_smul]

private theorem average_failure (E : Ω → M → Set Y)
    (hE : ∀ w i, MeasurableSet (E w i)) {r : ℝ}
    (h : ∀ i, (μ.prod γ).real {w | w.2 ∈ E w.1 i} ≤ r) :
    (∫ w, (ν.prod γ).real {z | z.2 ∈ E w z.1} ∂μ) ≤ r := by
  simp_rw [sections ν γ (E _) (hE _)]
  exact average_bound μ ν (fun w i => γ.real (E w i)) fun i =>
    (sections μ γ (fun w => E w i) (fun w => hE w i)).symm.trans_le (h i)

private theorem average_excess (F : Ω → M → Prop) {r : ℝ}
    (h : ∀ i, μ.real {w | F w i} ≤ r) :
    (∫ w, ν.real {i | F w i} ∂μ) ≤ r := by
  have hm (w : Ω) : MeasurableSet {i | F w i} := Set.toFinite _ |>.measurableSet
  simp_rw [← integral_indicator_one (hm _)]
  refine average_bound μ ν (fun w i => {j | F w j}.indicator 1 i) fun i => ?_
  refine le_trans (le_of_eq ?_) (h i)
  rw [← integral_indicator_one (Set.toFinite {w | F w i}).measurableSet]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  by_cases hw : F w i <;> simp [hw]

end Averaging

section Assembly

variable {m n : ℕ} {M N : Type} [Fintype M] [Fintype N] [Nonempty M] [Nonempty N]
    [MeasurableSpace M] [MeasurableSpace N]
    [MeasurableSingletonClass M] [MeasurableSingletonClass N]

local notation "γ" => Measure.pi (fun _ : Fin m => stdGaussian (Space n))

/-- The selected message pair indexes one long vector. The receiver
first unpacks its observation into blocks and runs the original decoder. -/
def assemble (X : M → Fin m → Space n) (d : (Fin m → Space n) → M) (hd : Measurable d) :
    User (m * n) where
  M := M
  X i := flatten m n (X i)
  decode := d ∘ (flatten m n).symm
  measurable_decode := hd.comp (measurable_flatten_symm m n)

theorem assemble_error (X : M → Fin m → Space n) (Y : N → Fin m → Space n)
    (d : (Fin m → Space n) → M) (e : (Fin m → Space n) → N)
    (hd : Measurable d) (he : Measurable e) (a : ℝ) :
    (assemble X d hd).error (assemble Y e he) a =
      (((Fano.uniform M).prod (Fano.uniform N)).prod γ).real
      {w | d (X w.1.1 + a • Y w.1.2 + w.2) ≠ w.1.1} := by
  let E : Set ((M × N) × (Fin m → Space n)) :=
    {w | d (X w.1.1 + a • Y w.1.2 + w.2) ≠ w.1.1}
  have hm : MeasurableSet E := by
    have hX : Measurable X := measurable_of_finite _
    have hY : Measurable Y := measurable_of_finite _
    exact (measurableSet_eq_fun
      (hd.comp (((hX.comp measurable_fst.fst).add
        ((hY.comp measurable_fst.snd).const_smul a)).add measurable_snd))
      measurable_fst.fst).compl
  let μ := (Fano.uniform M).prod (Fano.uniform N)
  have h := (MeasurePreserving.id μ).prod (measurePreserving_flatten_symm m n)
  refine Eq.trans ?_ (h.measureReal_preimage hm.nullMeasurableSet)
  change (μ.prod (stdGaussian (Space (m * n)))).real
    {w | d ((flatten m n).symm (flatten m n (X w.1.1) +
      a • flatten m n (Y w.1.2) + w.2)) ≠ w.1.1} = _
  simp only [map_add, map_smul, LinearEquiv.symm_apply_apply]
  rfl

theorem assemble_excess (X : M → Fin m → Space n) (d : (Fin m → Space n) → M)
    (hd : Measurable d) (A : ℝ) :
    (assemble X d hd).excess A =
      (Fano.uniform M).real {i | (m : ℝ) * n * A < ∑ k, ‖X i k‖ ^ 2} := by
  change (Fano.uniform M).real {i | ((m * n : ℕ) : ℝ) * A < ‖flatten m n (X i)‖ ^ 2} = _
  simp only [norm_flatten_sq, Nat.cast_mul]

variable {S T : Type} [MeasurableSpace S] [MeasurableSpace T]
    [Finite S] [Finite T] [MeasurableSingletonClass S] [MeasurableSingletonClass T]
    (μ : Measure S) (ν : Measure T) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (X : S → M → Fin m → Space n) (Y : T → N → Fin m → Space n)
    (d : S × T → (Fin m → Space n) → M) (e : T × S → (Fin m → Space n) → N)
    (hd : ∀ w, Measurable (d w)) (he : ∀ w, Measurable (e w))
    {a b A B ε η r s : ℝ}

private theorem expected_error
    (h : ∀ i j, ((μ.prod ν).prod γ).real
      {w | d w.1 (X w.1.1 i + a • Y w.1.2 j + w.2) ≠ i} ≤ ε) :
    (∫ w, (assemble (X w.1) (d w) (hd w)).error
      (assemble (Y w.2) (e w.swap) (he w.swap)) a ∂μ.prod ν) ≤ ε := by
  simp_rw [assemble_error]
  refine average_failure (μ.prod ν) ((Fano.uniform M).prod (Fano.uniform N)) γ
    (fun w z => {y | d w (X w.1 z.1 + a • Y w.2 z.2 + y) ≠ z.1}) ?_
    (fun z => h z.1 z.2)
  exact fun w _ => (measurableSet_eq_fun
    ((hd w).comp (measurable_const.add measurable_id)) measurable_const).compl

omit [Finite T] [MeasurableSingletonClass T] in
private theorem expected_excess
    (h : ∀ i, μ.real {w | (m : ℝ) * n * A < ∑ k, ‖X w i k‖ ^ 2} ≤ r) :
    (∫ w, (assemble (X w.1) (d w) (hd w)).excess A ∂μ.prod ν) ≤ r := by
  simp_rw [assemble_excess]
  rw [integral_fun_fst (fun w => (Fano.uniform M).real
    {i | (m : ℝ) * n * A < ∑ k, ‖X w i k‖ ^ 2}), probReal_univ, one_smul]
  exact average_excess μ (Fano.uniform M)
    (fun w i => (m : ℝ) * n * A < ∑ k, ‖X w i k‖ ^ 2) h

end Assembly

section Selection

variable {Ω : Type} [MeasurableSpace Ω] [Finite Ω] [MeasurableSingletonClass Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {n : ℕ} (U V : Ω → User n)
    {a b A B ε η r s : ℝ}

/-- Select the books jointly, before replacing the over-budget words.
There is no requirement that each of the four losses separately attain
its mean on the same pair of books. -/
theorem select_repaired
    (h₁ : (∫ w, (U w).error (V w) a ∂μ) ≤ ε)
    (h₂ : (∫ w, (V w).error (U w) b ∂μ) ≤ η)
    (h₃ : (∫ w, (U w).excess A ∂μ) ≤ r)
    (h₄ : (∫ w, (V w).excess B ∂μ) ≤ s) :
    ∃ w, error a b ((U w).repair A) ((V w).repair B) ≤ ε + η + r + s := by
  let L (w : Ω) := (U w).error (V w) a + (V w).error (U w) b +
    (U w).excess A + (V w).excess B
  obtain ⟨w, hw⟩ := exists_le_integral (show Integrable L μ from Integrable.of_finite)
  refine ⟨w, (error_repair (U w) (V w) a b A B).trans ?_⟩
  have hb : error a b (U w) (V w) + (U w).excess A + (V w).excess B ≤ L w :=
    add_le_add_left (add_le_add_left (error_le (U w) (V w) a b) _) _
  refine hb.trans (hw.trans ?_)
  unfold L
  rw [integral_add Integrable.of_finite Integrable.of_finite,
    integral_add Integrable.of_finite Integrable.of_finite,
    integral_add Integrable.of_finite Integrable.of_finite]
  exact add_le_add (add_le_add (add_le_add h₁ h₂) h₃) h₄

end Selection

end Letters.Operational

namespace Letters.Sender

open MeasureTheory Channel Operational

variable {n m : ℕ} (u v : Sender n)
    {C P D R : Type} [Fintype C] [Fintype P] [Fintype D] [Fintype R]
    [Nonempty C] [Nonempty P] [Nonempty D] [Nonempty R]
    [MeasurableSpace C] [MeasurableSpace P] [MeasurableSpace D] [MeasurableSpace R]
    [MeasurableSingletonClass C] [MeasurableSingletonClass P]
    [MeasurableSingletonClass D] [MeasurableSingletonClass R]
    {a b A B ε η : ℝ}

/-- The two packing estimates for fixed messages yield a pair of codes
of length m n. Every transmitted word meets its budget. The two rates
use the original alphabets, including all messages whose words changed. -/
theorem extract_code (hA : 0 ≤ A) (hB : 0 ≤ B)
    (d : u.Book C P m × v.Book D R m → (Fin m → Space n) → C × P)
    (e : v.Book D R m × u.Book C P m → (Fin m → Space n) → D × R)
    (hd : ∀ w, Measurable (d w)) (he : ∀ w, Measurable (e w))
    (h₁ : ∀ i j, (u.blockLaw v C P D R m).real
      {w | d w.1 (u.word w.1.1 i + a • v.word w.1.2 j + w.2) ≠ i} ≤ ε)
    (h₂ : ∀ j i, (v.blockLaw u D R C P m).real
      {w | e w.1 (v.word w.1.1 j + b • u.word w.1.2 i + w.2) ≠ j} ≤ η) :
    ∃ U V : User (m * n), U.energy A ∧ V.energy B ∧
      U.rate = Real.log (Fintype.card (C × P)) / ((m * n : ℕ) : ℝ) ∧
      V.rate = Real.log (Fintype.card (D × R)) / ((m * n : ℕ) : ℝ) ∧
      error a b U V ≤ ε + η + u.powerRisk A m + v.powerRisk B m := by
  have : Finite (u.Book C P m) := inferInstance
  have : Finite (v.Book D R m) := inferInstance
  have : MeasurableSingletonClass (u.Book C P m) := inferInstance
  have : MeasurableSingletonClass (v.Book D R m) := inferInstance
  let μ := u.bookLaw C P m
  let ν := v.bookLaw D R m
  let U (w : u.Book C P m × v.Book D R m) := assemble (u.word w.1) (d w) (hd w)
  let V (w : u.Book C P m × v.Book D R m) := assemble (v.word w.2) (e w.swap) (he w.swap)
  have hU := expected_error μ ν u.word v.word d e hd he (a := a) h₁
  have hV := expected_error ν μ v.word u.word e d he hd (a := b) h₂
  have hx := expected_excess μ ν u.word d hd (A := A) (r := u.powerRisk A m)
    (fun i => (u.word_power_real i A m).le)
  have hy := expected_excess ν μ v.word e he (A := B) (r := v.powerRisk B m)
    (fun j => (v.word_power_real j B m).le)
  rw [← integral_prod_swap] at hV hy
  obtain ⟨w, hw⟩ := select_repaired (μ.prod ν) U V hU hV hx hy
  exact ⟨(U w).repair A, (V w).repair B, (U w).repair_energy hA,
    (V w).repair_energy hB, rfl, rfl, hw⟩

end Letters.Sender
