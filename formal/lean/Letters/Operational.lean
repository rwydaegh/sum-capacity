import Letters.Channel
import Letters.Fano

/-! Operational rate pairs for the real Gaussian interference channel.
A code of length n consists of two users at this length. Their finite
message alphabets may themselves be products of layer indices. -/

noncomputable section

namespace Letters.Operational

open MeasureTheory ProbabilityTheory Channel

/-- An encoder and a decoder for one sender. Equal codewords are allowed. -/
structure User (n : ℕ) where
  M : Type
  [finite : Fintype M]
  [nonempty : Nonempty M]
  [space : MeasurableSpace M]
  [singleton : MeasurableSingletonClass M]
  X : M → Space n
  decode : Space n → M
  measurable_decode : Measurable decode

attribute [instance] User.finite User.nonempty User.space User.singleton

variable {n : ℕ} (u v : User n)

/-- Rate in ordinary nats per channel use. -/
def User.rate : ℝ := Real.log (Fintype.card u.M) / (n : ℝ)

/-- The energy constraint holds for every individual message. -/
def User.energy (P : ℝ) : Prop := ∀ i, ‖u.X i‖ ^ 2 ≤ n * P

/-- Use the entire codeword as a single private letter. -/
def User.input : Channel.Input n where
  Ω := u.M
  μ := Fano.uniform u.M
  W := Unit
  label := fun _ => ()
  X := u.X
  measurable_label := measurable_const
  measurable_X := measurable_of_finite _
  energy := Integrable.of_finite

/-- Error probability at the desired receiver in its individual experiment. -/
def User.error (a : ℝ) : ℝ :=
  (((Fano.uniform u.M).prod (Fano.uniform v.M)).prod (stdGaussian (Space n))).real
    {w | u.decode (u.X w.1.1 + a • v.X w.1.2 + w.2) ≠ w.1.1}

abbrev Sample := (u.M × v.M) × (Space n × Space n)

/-- Independent uniform messages and independent standard Gaussian noises. -/
def law : Measure (Sample u v) :=
  ((Fano.uniform u.M).prod (Fano.uniform v.M)).prod
    ((stdGaussian (Space n)).prod (stdGaussian (Space n)))

instance law_probability : IsProbabilityMeasure (law u v) := by
  unfold law
  infer_instance

variable (a b : ℝ)

def failure₁ : Set (Sample u v) :=
  {w | u.decode (u.X w.1.1 + a • v.X w.1.2 + w.2.1) ≠ w.1.1}

def failure₂ : Set (Sample u v) :=
  {w | v.decode (v.X w.1.2 + b • u.X w.1.1 + w.2.2) ≠ w.1.2}

/-- Average probability that at least one receiver is wrong. -/
def error (a b : ℝ) (u v : User n) : ℝ :=
  (law u v).real (failure₁ u v a ∪ failure₂ u v b)

/-- Codes can have arbitrary finite alphabets and arbitrarily large block
length. A single tolerance controls both rate losses and the joint error. -/
def region (a b P Q : ℝ) : Set (ℝ × ℝ) :=
  {z | 0 ≤ z.1 ∧ 0 ≤ z.2 ∧ ∀ ε : ℝ, 0 < ε → ∀ N : ℕ,
    ∃ n : ℕ, 0 < n ∧ N ≤ n ∧ ∃ u v : User n,
      u.energy P ∧ v.energy Q ∧ z.1 - ε ≤ u.rate ∧ z.2 - ε ≤ v.rate ∧ error a b u v ≤ ε}

def sumCapacity (a b P Q : ℝ) : ℝ :=
  sSup ((fun z : ℝ × ℝ => z.1 + z.2) '' region a b P Q)

theorem User.rate_nonneg : 0 ≤ u.rate := by
  apply div_nonneg _ (Nat.cast_nonneg _)
  exact Real.log_nonneg (by exact_mod_cast Fintype.card_pos (α := u.M))

theorem User.power_le {P : ℝ} (hn : 0 < n) (hu : u.energy P) :
    u.input.power ≤ P := by
  change (∫ i, ‖u.X i‖ ^ 2 ∂Fano.uniform u.M) / (n : ℝ) ≤ P
  rw [div_le_iff₀ (by exact_mod_cast hn : 0 < (n : ℝ))]
  have h := integral_mono (μ := Fano.uniform u.M) (f := fun i => ‖u.X i‖ ^ 2)
    Integrable.of_finite (integrable_const (n * P)) hu
  rwa [integral_const, probReal_univ, one_smul, mul_comm (n : ℝ)] at h

private theorem measurable_failure : MeasurableSet
    {w : (u.M × v.M) × Space n |
      u.decode (u.X w.1.1 + a • v.X w.1.2 + w.2) ≠ w.1.1} := by
  have hu : Measurable u.X := measurable_of_finite _
  have hv : Measurable v.X := measurable_of_finite _
  have hd := u.measurable_decode
  exact (measurableSet_eq_fun (by fun_prop) (by fun_prop)).compl

/-- Project the common experiment to the first receiver. -/
theorem first_error : (law u v).real (failure₁ u v a) = u.error v a := by
  have h : MeasurePreserving (fun w : Sample u v => (w.1, w.2.1))
      (law u v) (((Fano.uniform u.M).prod (Fano.uniform v.M)).prod (stdGaussian (Space n))) :=
    (MeasurePreserving.id _).prod measurePreserving_fst
  exact congrArg ENNReal.toReal (h.measure_preimage (measurable_failure u v a).nullMeasurableSet)

/-- Project to the second receiver and put its own message first. -/
theorem second_error : (law u v).real (failure₂ u v b) = v.error u b := by
  have h : MeasurePreserving (fun w : Sample u v => (w.1.swap, w.2.2))
      (law u v) (((Fano.uniform v.M).prod (Fano.uniform u.M)).prod (stdGaussian (Space n))) :=
    Measure.measurePreserving_swap.prod measurePreserving_snd
  exact congrArg ENNReal.toReal (h.measure_preimage (measurable_failure v u b).nullMeasurableSet)

theorem first_le_error : u.error v a ≤ error a b u v := by
  rw [← first_error]
  exact measureReal_mono Set.subset_union_left

theorem second_le_error : v.error u b ≤ error a b u v := by
  rw [← second_error u v]
  exact measureReal_mono Set.subset_union_right

theorem error_le : error a b u v ≤ u.error v a + v.error u b := by
  rw [← first_error, ← second_error u v]
  exact measureReal_union_le _ _

def silence (n : ℕ) : User n where
  M := Unit
  X := fun _ => 0
  decode := fun _ => ()
  measurable_decode := measurable_const

theorem silence_error : error a b (silence n) (silence n) = 0 := by
  have : Subsingleton (silence n).M := inferInstanceAs (Subsingleton Unit)
  have he : failure₁ (silence n) (silence n) a = ∅ := by
    exact Set.eq_empty_of_forall_notMem fun _ h => h (Subsingleton.elim _ _)
  have he' : failure₂ (silence n) (silence n) b = ∅ := by
    exact Set.eq_empty_of_forall_notMem fun _ h => h (Subsingleton.elim _ _)
  rw [error, he, he', Set.union_empty, measureReal_empty]

theorem zero_mem {P Q : ℝ} (hP : 0 ≤ P) (hQ : 0 ≤ Q) :
    (0, 0) ∈ region a b P Q := by
  refine ⟨le_rfl, le_rfl, fun ε hε N => ⟨N + 1, Nat.succ_pos _, Nat.le_succ _,
    silence _, silence _, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro i
    change ‖(0 : Space (N + 1))‖ ^ 2 ≤ _
    rw [norm_zero, zero_pow (by decide : 2 ≠ 0)]
    positivity
  · intro i
    change ‖(0 : Space (N + 1))‖ ^ 2 ≤ _
    rw [norm_zero, zero_pow (by decide : 2 ≠ 0)]
    positivity
  · exact (sub_nonpos.mpr hε.le).trans (User.rate_nonneg _)
  · exact (sub_nonpos.mpr hε.le).trans (User.rate_nonneg _)
  · rw [silence_error]
    exact hε.le

/-- Probability of exceeding the energy budget under a uniform message. -/
def User.excess (P : ℝ) : ℝ :=
  (Fano.uniform u.M).real {i | n * P < ‖u.X i‖ ^ 2}

/-- Silence every word that exceeds the budget. The set of messages,
the rate and the decoder are unchanged. -/
def User.repair (P : ℝ) : User n :=
  {u with X := fun i => if ‖u.X i‖ ^ 2 ≤ n * P then u.X i else 0}

theorem User.repair_energy {P : ℝ} (hP : 0 ≤ P) : (u.repair P).energy P := by
  intro i
  change ‖if ‖u.X i‖ ^ 2 ≤ n * P then u.X i else 0‖ ^ 2 ≤ _
  split
  · assumption
  · rw [norm_zero, zero_pow (by decide : 2 ≠ 0)]
    positivity

theorem User.repair_rate (P : ℝ) : (u.repair P).rate = u.rate := rfl

/-- Only message pairs containing a replaced word can produce a new
error. The bound also covers the case when both words are replaced. -/
theorem error_repair (P Q : ℝ) :
    error a b (u.repair P) (v.repair Q) ≤ error a b u v + u.excess P + v.excess Q := by
  let A := {i | n * P < ‖u.X i‖ ^ 2}
  let B := {j | n * Q < ‖v.X j‖ ^ 2}
  let C : Set (Sample u v) := {w | w.1.1 ∈ A}
  let D : Set (Sample u v) := {w | w.1.2 ∈ B}
  have hC : (law u v).real C = u.excess P := by
    have h : MeasurePreserving (fun w : Sample u v => w.1.1) (law u v) (Fano.uniform u.M) :=
      measurePreserving_fst.comp measurePreserving_fst
    exact congrArg ENNReal.toReal (h.measure_preimage (Set.toFinite A).measurableSet.nullMeasurableSet)
  have hD : (law u v).real D = v.excess Q := by
    have h : MeasurePreserving (fun w : Sample u v => w.1.2) (law u v) (Fano.uniform v.M) :=
      measurePreserving_snd.comp measurePreserving_fst
    exact congrArg ENNReal.toReal (h.measure_preimage (Set.toFinite B).measurableSet.nullMeasurableSet)
  let F := failure₁ u v a ∪ failure₂ u v b
  have sub : failure₁ (u.repair P) (v.repair Q) a ∪ failure₂ (u.repair P) (v.repair Q) b ⊆
      (F ∪ C) ∪ D := by
    intro w hw
    by_cases h₁ : ‖u.X w.1.1‖ ^ 2 ≤ n * P
    · by_cases h₂ : ‖v.X w.1.2‖ ^ 2 ≤ n * Q
      · apply Or.inl
        apply Or.inl
        have hx : (u.repair P).X w.1.1 = u.X w.1.1 := ite_eq_left h₁
        have hy : (v.repair Q).X w.1.2 = v.X w.1.2 := ite_eq_left h₂
        change u.decode ((u.repair P).X w.1.1 + a • (v.repair Q).X w.1.2 + w.2.1) ≠ w.1.1 ∨
          v.decode ((v.repair Q).X w.1.2 + b • (u.repair P).X w.1.1 + w.2.2) ≠ w.1.2 at hw
        rw [hx, hy] at hw
        exact hw
      · exact Or.inr (lt_of_not_ge h₂)
    · exact Or.inl (Or.inr (lt_of_not_ge h₁))
  rw [← hC, ← hD]
  refine (measureReal_mono (μ := law u v) sub).trans ?_
  exact (measureReal_union_le _ _).trans (add_le_add_left (measureReal_union_le _ _) _)

end Letters.Operational

