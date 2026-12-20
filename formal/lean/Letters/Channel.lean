import Letters.Separation
import Letters.Smoothed

/-! Gaussian Han–Kobayashi letters. Each user draws a label and an input
on a single probability space. The product measure makes the two draws
independent. Each entropy includes fresh standard Gaussian noise. -/

noncomputable section

namespace Letters.Channel

open MeasureTheory Averaging Smoothed

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- An arbitrary common label and a vector of finite energy. The sample
space may include the user's private randomness. -/
structure Input (n : ℕ) where
  Ω : Type
  [space : MeasurableSpace Ω]
  μ : Measure Ω
  [prob : IsProbabilityMeasure μ]
  W : Type
  [labelSpace : MeasurableSpace W]
  [borel : StandardBorelSpace W]
  label : Ω → W
  X : Ω → Space n
  measurable_label : Measurable label
  measurable_X : Measurable X
  energy : Integrable (fun ω => ‖X ω‖ ^ 2) μ

attribute [instance] Input.space Input.prob Input.labelSpace Input.borel

variable {n : ℕ}

def Input.power (x : Input n) : ℝ := (∫ ω, ‖x.X ω‖ ^ 2 ∂x.μ) / n

/-- The first argument is the desired user. The signed gain multiplies the
second user's signal. The two flags select the labels known to the receiver. -/
def output (a : ℝ) (x y : Input n) (u v : Bool) : ℝ :=
  let μ := x.μ.prod y.μ
  let Y := fun w : x.Ω × y.Ω => x.X w.1 + a • y.X w.2
  match u, v with
  | true, true => entropyGiven μ (fun w => (x.label w.1, y.label w.2)) Y
  | false, true => entropyGiven μ (fun w => y.label w.2) Y
  | true, false => entropyGiven μ (fun w => x.label w.1) Y
  | false, false => entropyGiven μ (fun _ => ()) Y

/-- After subtracting the known desired input, only the other user's
signal and the noise remain. -/
def residual (a : ℝ) (x y : Input n) : ℝ :=
  entropyGiven (x.μ.prod y.μ) (fun w => y.label w.2) (fun w => a • y.X w.2)

def row (a : ℝ) (x y : Input n) (u v : Bool) : ℝ :=
  2 / (n : ℝ) * (output a x y u v - residual a x y)

/-- The first gain is the cross coefficient at receiver one, the second
is the cross coefficient at receiver two. -/
def rows (a b : ℝ) (x y : Input n) : Rows :=
  ⟨row a x y true true, row a x y false true, row a x y true false, row a x y false false,
   row b y x true true, row b y x false true, row b y x true false, row b y x false false⟩

/-- Public states carry integrable powers and rows. The length and the
two input laws may vary with the state. Budgets enter only in Feasible. -/
def laws (a b : ℝ) : Separation.Family := fun d =>
  {s | ∀ᵐ h ∂s.μ, ∃ n : ℕ, 0 < n ∧ n ≤ d ∧ ∃ x y : Input n,
    s.x h = rows a b x y ∧ s.p h = x.power ∧ s.q h = y.power}


/-- Coupling the output to the interference-plus-noise observation gives a
uniform affine bound on the individual rate. Neither the interference power
nor its sign enters the estimate. -/
theorem b_le (a : ℝ) (x y : Input n) (hn : 0 < n) :
    row a x y false true ≤ 1 + 2 * x.power := by
  let μ := x.μ.prod y.μ
  let X := fun w : x.Ω × y.Ω => x.X w.1
  let Z := fun w : x.Ω × y.Ω => a • y.X w.2
  let L := fun w : x.Ω × y.Ω => y.label w.2
  have hX : Measurable X := x.measurable_X.comp measurable_fst
  have hY : Measurable (fun w : x.Ω × y.Ω => y.X w.2) := y.measurable_X.comp measurable_snd
  have hZ : Measurable Z := hY.const_smul a
  have hL : Measurable L := y.measurable_label.comp measurable_snd
  have hx : MemLp X 2 μ :=
    (memLp_two_iff_integrable_sq_norm hX.aestronglyMeasurable).mpr (x.energy.comp_fst y.μ)
  have hz : MemLp Z 2 μ :=
    ((memLp_two_iff_integrable_sq_norm hY.aestronglyMeasurable).mpr
      (y.energy.comp_snd x.μ)).const_smul a
  have h := entropyGiven_continuity (μ := μ) hL (hX.add hZ) hZ
    ((memLp_two_iff_integrable_sq_norm (hX.add hZ).aestronglyMeasurable).mp (hx.add hz))
    ((memLp_two_iff_integrable_sq_norm hZ.aestronglyMeasurable).mp hz)
  let e := ∫ ω, ‖x.X ω‖ ^ 2 ∂x.μ
  have he : 0 ≤ e := integral_nonneg fun _ => sq_nonneg _
  have hid : (∫ w, ‖(X + Z) w - Z w‖ ^ 2 ∂μ) = e := by
    simp only [Pi.add_apply, add_sub_cancel_right]
    exact (integral_fun_fst (μ := x.μ) (ν := y.μ) (fun ω => ‖x.X ω‖ ^ 2)).trans
      (by rw [probReal_univ, one_smul])
  rw [hid] at h
  simp only [Space, finrank_euclideanSpace_fin] at h
  have hm : 2 * (output a x y false true - residual a x y) ≤ (n : ℝ) + 2 * e := by
    have hsq := sq_nonneg (Real.sqrt n - Real.sqrt e)
    rw [sub_sq, Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt he] at hsq
    change 2 * (entropyGiven μ L (X + Z) - entropyGiven μ L Z) ≤ _
    linarith only [(le_abs_self _).trans h, hsq]
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  change 2 / (n : ℝ) * _ ≤ 1 + 2 * (e / n)
  rw [div_mul_eq_mul_div, ← mul_div_assoc]
  refine (div_le_div_of_nonneg_right hm hn'.le).trans_eq ?_
  rw [add_div, div_self hn'.ne']

/-- This bound uses only the two individual rate constraints and the
average power budgets. -/
theorem sum_le (a b : ℝ) {d : ℕ} {P Q : ℝ} {s : Scheme.{0}}
    (hs : s ∈ laws a b d) (hp : Feasible s P Q) {r : Rates} (hr : (average s).Allows r) :
    r.sum ≤ 1 + P + Q := by
  simp only [laws, Set.mem_ofPred_eq] at hs
  have h₁ : (average s).b₁ ≤ 1 + 2 * P := by
    calc
      _ ≤ ∫ h, 1 + 2 * s.p h ∂s.μ := by
        apply integral_mono_ae s.int_b₁ ((integrable_const _).fun_add (s.int_p.const_mul _))
        filter_upwards [hs] with h hh
        obtain ⟨n, hn, _, x, y, he, hx, _⟩ := hh
        rw [he, hx]
        exact b_le a x y hn
      _ ≤ _ := by
        rw [integral_add (integrable_const _) (s.int_p.const_mul _), integral_const_mul,
          integral_const, probReal_univ, one_smul]
        linarith only [hp.1]
  have h₂ : (average s).b₂ ≤ 1 + 2 * Q := by
    calc
      _ ≤ ∫ h, 1 + 2 * s.q h ∂s.μ := by
        apply integral_mono_ae s.int_b₂ ((integrable_const _).fun_add (s.int_q.const_mul _))
        filter_upwards [hs] with h hh
        obtain ⟨n, hn, _, x, y, he, _, hy⟩ := hh
        rw [he, hy]
        exact b_le b y x hn
      _ ≤ _ := by
        rw [integral_add (integrable_const _) (s.int_q.const_mul _), integral_const_mul,
          integral_const, probReal_univ, one_smul]
        linarith only [hp.2]
  unfold Rates.sum
  linarith only [hr.b₁, hr.b₂, h₁, h₂]

theorem bddAbove (a b : ℝ) (d : ℕ) (P Q : ℝ) :
    BddAbove (Separation.sums (laws a b d) P Q) := by
  have hsub : region (laws a b d) P Q ⊆ {w : ℝ × ℝ | w.1 + w.2 ≤ 1 + P + Q} := by
    rintro _ ⟨s, hs, hp, r, hr, rfl⟩
    change r.pair.1 + r.pair.2 ≤ _
    rw [Rates.pair_sum]
    exact sum_le a b hs hp hr
  refine ⟨1 + P + Q, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  exact closure_minimal hsub
    (isClosed_le (continuous_fst.add continuous_snd) continuous_const) hz

/-- Conditioning standard Gaussian noise on any label leaves its entropy
unchanged. -/
theorem entropyGiven_zero {Ω W : Type} [MeasurableSpace Ω] [MeasurableSpace W]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {L : Ω → W} (hL : Measurable L) :
    entropyGiven μ L (fun _ => (0 : Space n)) =
      entropy (Measure.dirac (0 : Space n)) id := by
  have : IsProbabilityMeasure (μ.map L) :=
    (Measure.isProbabilityMeasure_map_iff hL.aemeasurable).mpr inferInstance
  unfold entropyGiven conditional
  refine Eq.trans ?_ (show (∫ _w, entropy (Measure.dirac (0 : Space n)) id ∂μ.map L) =
    entropy (Measure.dirac (0 : Space n)) id by rw [integral_const, probReal_univ, one_smul])
  apply integral_congr_ae
  filter_upwards [ProbabilityTheory.condDistrib_const (μ := μ) hL.aemeasurable
    (0 : Space n)] with w hw
  rw [hw, ProbabilityTheory.Kernel.deterministic_apply]

def silent (n : ℕ) : Input n where
  Ω := Unit
  μ := Measure.dirac ()
  W := Unit
  label := id
  X := fun _ => 0
  measurable_label := measurable_id
  measurable_X := measurable_const
  energy := integrable_const _

theorem silent_power (n : ℕ) : (silent n).power = 0 := by
  change (∫ _ : Unit, ‖(0 : Space n)‖ ^ 2 ∂Measure.dirac ()) / n = 0
  rw [integral_dirac, norm_zero, zero_pow (by decide : 2 ≠ 0), zero_div]

theorem silent_row (n : ℕ) (a : ℝ) (u v : Bool) :
    row a (silent n) (silent n) u v = 0 := by
  unfold row
  refine mul_eq_zero_of_right _ (sub_eq_zero.mpr ?_)
  cases u <;> cases v <;> simp only [output, residual, silent, smul_zero, add_zero]
  rw [entropyGiven_zero, entropyGiven_zero] <;> fun_prop

/-- A single state as a public scheme. -/
def single (a b : ℝ) (x y : Input n) : Scheme.{0} where
  Ω := Unit
  μ := Measure.dirac ()
  x := fun _ => rows a b x y
  p := fun _ => x.power
  q := fun _ => y.power
  int_p := integrable_const _
  int_q := integrable_const _
  int_a₁ := integrable_const _
  int_b₁ := integrable_const _
  int_c₁ := integrable_const _
  int_d₁ := integrable_const _
  int_a₂ := integrable_const _
  int_b₂ := integrable_const _
  int_c₂ := integrable_const _
  int_d₂ := integrable_const _

theorem single_mem (a b : ℝ) (x y : Input n) {d : ℕ} (hn : 0 < n) (hd : n ≤ d) :
    single a b x y ∈ laws a b d :=
  ae_of_all _ fun _ => ⟨n, hn, hd, x, y, rfl, rfl, rfl⟩

theorem single_average (a b : ℝ) (x y : Input n) :
    average (single a b x y) = rows a b x y := by
  unfold Averaging.average single
  simp only [integral_dirac]

theorem single_feasible (a b : ℝ) (x y : Input n) {P Q : ℝ} :
    Feasible (single a b x y) P Q ↔ x.power ≤ P ∧ y.power ≤ Q := by
  change ((∫ _ : Unit, x.power ∂Measure.dirac ()) ≤ P ∧
    (∫ _ : Unit, y.power ∂Measure.dirac ()) ≤ Q) ↔ _
  rw [integral_dirac, integral_dirac]

theorem zero_mem (a b : ℝ) {d : ℕ} (hd : 0 < d) {P Q : ℝ} (hP : 0 ≤ P) (hQ : 0 ≤ Q) :
    (0, 0) ∈ region (laws a b d) P Q := by
  refine ⟨_, single_mem a b (silent 1) (silent 1) Nat.one_pos hd,
    (single_feasible ..).mpr ?_, ⟨0, 0, 0, 0⟩, ?_, ?_⟩
  · rw [silent_power]
    exact ⟨hP, hQ⟩
  · rw [single_average]
    exact ⟨⟨le_rfl, le_rfl, le_rfl, le_rfl⟩, by simp [rows, silent_row],
      by simp [rows, silent_row], by simp [rows, silent_row], by simp [rows, silent_row],
      by simp [rows, silent_row], by simp [rows, silent_row], by simp [rows, silent_row],
      by simp [rows, silent_row]⟩
  · simp [Rates.pair]

theorem region_nonempty (a b : ℝ) {d : ℕ} (hd : 0 < d) {P Q : ℝ} (hP : 0 ≤ P) (hQ : 0 ≤ Q) :
    (region (laws a b d) P Q).Nonempty :=
  ⟨_, zero_mem a b hd hP hQ⟩

end Letters.Channel
