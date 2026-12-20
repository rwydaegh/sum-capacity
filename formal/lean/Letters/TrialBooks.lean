import Letters.PackingLLN
import Letters.RandomTree

/-!
# Repeated random codebooks

Each sender draws one independent superposition tree per block. The
message indices are fixed throughout the transmission. Reordering the
product space places each pair of trees beside its own Gaussian noise.
-/

noncomputable section
namespace Letters.Sender

open MeasureTheory ProbabilityTheory Channel Filter
open scoped Topology

variable {n : ℕ} (u v : Sender n)

abbrev Book (C P : Type) (m : ℕ) := Fin m → u.Tree C P

def bookLaw (C P : Type) [Fintype C] [Fintype P] (m : ℕ) : Measure (u.Book C P m) :=
  Measure.pi (fun _ : Fin m => u.treeLaw C P)

instance bookLaw_probability (C P : Type) [Fintype C] [Fintype P] (m : ℕ) :
    IsProbabilityMeasure (u.bookLaw C P m) := by
  unfold bookLaw
  infer_instance

/-- A fixed pair of layer indices selects the same branch and private
position in every tree. -/
def word {C P : Type} {m : ℕ} (T : u.Book C P m) (i : C × P) (k : Fin m) : Space n :=
  u.X (u.entry (T k) i.1 i.2).2

variable {C P D R : Type} [Fintype C] [Fintype P] [Fintype D] [Fintype R]

theorem word_measurable (i : C × P) (m : ℕ) : Measurable (fun T : u.Book C P m => u.word T i) :=
  measurable_of_finite _

/-- The selected entries have the same product law for every fixed message,
regardless of the number of branches and private positions. -/
theorem entries_preserving (i : C × P) (m : ℕ) :
    MeasurePreserving (fun T : u.Book C P m => fun k => u.entry (T k) i.1 i.2)
      (u.bookLaw C P m) (Measure.pi (fun _ : Fin m => u.joint.dist)) :=
  measurePreserving_pi (fun _ : Fin m => u.treeLaw C P) (fun _ => u.joint.dist)
    (f := fun _ T => u.entry T i.1 i.2) (fun _ => u.entry_preserving i.1 i.2)

/-- The probability of an energy violation depends only on the sender,
the budget, and the number of blocks. -/
def powerRisk (A : ℝ) (m : ℕ) : ℝ :=
  (Measure.pi (fun _ : Fin m => u.joint.dist)).real
    {x | (m : ℝ) * ((n : ℝ) * A) < ∑ k, ‖u.X (x k).2‖ ^ 2}

theorem word_power_real (i : C × P) (A : ℝ) (m : ℕ) :
    (u.bookLaw C P m).real {T | (m : ℝ) * n * A < ∑ k, ‖u.word T i k‖ ^ 2} =
      u.powerRisk A m := by
  have h := (u.entries_preserving i m).measureReal_preimage
    ((Set.toFinite {x : Fin m → u.W × u.I |
      (m : ℝ) * ((n : ℝ) * A) < ∑ k, ‖u.X (x k).2‖ ^ 2}).measurableSet.nullMeasurableSet)
  simp only [Set.preimage_ofPred_eq] at h
  rw [mul_assoc, powerRisk]
  exact h

/-- A strict average power constraint suffices for the fraction of
over-budget words to tend to zero in expectation. -/
theorem powerRisk_tendsto {A : ℝ}
    (ha : (∫ i, ‖u.X i.2‖ ^ 2 ∂u.joint.dist) < (n : ℝ) * A) :
    Tendsto (u.powerRisk A) atTop (𝓝 0) :=
  PackingLLN.upper (f := fun i : u.W × u.I => ‖u.X i.2‖ ^ 2)
    (measurable_of_finite _) Integrable.of_finite ha

section Pair

variable (C P D R)

/-- Independent codebooks and one receiver's fresh noise. -/
def blockLaw (m : ℕ) : Measure ((u.Book C P m × v.Book D R m) × (Fin m → Space n)) :=
  ((u.bookLaw C P m).prod (v.bookLaw D R m)).prod
    (Measure.pi (fun _ : Fin m => stdGaussian (Space n)))

instance blockLaw_probability (m : ℕ) : IsProbabilityMeasure (u.blockLaw v C P D R m) := by
  unfold blockLaw
  infer_instance

/-- Reading the other receiver first exchanges the independent codebooks. -/
theorem blockLaw_swap (m : ℕ) :
    MeasurePreserving (Prod.map Prod.swap id)
      (u.blockLaw v C P D R m) (v.blockLaw u D R C P m) :=
  Measure.measurePreserving_swap.prod (MeasurePreserving.id _)

private theorem pair_arrays {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) (ν : Measure B) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (m : ℕ) :
    MeasurePreserving (fun w : (Fin m → A) × (Fin m → B) => fun k => (w.1 k, w.2 k))
      ((Measure.pi (fun _ : Fin m => μ)).prod (Measure.pi (fun _ : Fin m => ν)))
      (Measure.pi (fun _ : Fin m => μ.prod ν)) :=
  (measurePreserving_arrowProdEquivProdArrow A B (Fin m) (fun _ => μ) (fun _ => ν)).symm
    (MeasurableEquiv.arrowProdEquivProdArrow A B (Fin m))

/-- The two codebooks and the noise may equally be sampled independently
block by block. -/
theorem blockLaw_preserving (m : ℕ) :
    MeasurePreserving
      (fun w : (u.Book C P m × v.Book D R m) × (Fin m → Space n) =>
        fun k => ((w.1.1 k, w.1.2 k), w.2 k))
      (u.blockLaw v C P D R m)
      (Measure.pi (fun _ : Fin m =>
        ((u.treeLaw C P).prod (v.treeLaw D R)).prod (stdGaussian (Space n)))) :=
  (pair_arrays ((u.treeLaw C P).prod (v.treeLaw D R)) (stdGaussian (Space n)) m).comp
    ((pair_arrays (u.treeLaw C P) (v.treeLaw D R) m).prod (MeasurePreserving.id _))

end Pair
end Letters.Sender
