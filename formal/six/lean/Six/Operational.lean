import Six.Basic
import Letters.CenterChannel
import Letters.ConditionalShift
import Letters.PilotCode
import Letters.ActiveCap

/-! The converse starts from independent finite inputs at the two
unintended receivers. All entropies and energies below refer to the
entire word, with no division by its length. -/

noncomputable section

namespace Six

open Letters Letters.Channel Letters.Operational MeasureTheory ProbabilityTheory Real
open scoped RealInnerProductSpace

/-- A centered word with finite support. Distinct indices may represent
the same input, and zero masses are allowed. -/
structure Word (n : ℕ) where
  I : Type
  [finite : Fintype I]
  [space : MeasurableSpace I]
  [singleton : MeasurableSingletonClass I]
  p : Entropy.Law I
  X : I → Space n
  centered : ∑ i, p.prob i • X i = 0

attribute [instance] Word.finite Word.space Word.singleton

variable {n : ℕ} {a b g α P Q w t : ℝ}

namespace Word

variable (x y : Word n)

def energy : ℝ := ∑ i, x.p.prob i * ‖x.X i‖ ^ 2

/-- Twice the differential entropy of the signal with isotropic noise of
variance t, less twice the entropy of standard Gaussian noise. -/
def H (t : ℝ) : ℝ :=
  2 * ShiftLaw.scaledEntropy (√t) x.p x.X - n * (1 + log (2 * π))

/-- The two index draws are independent. -/
def join (a : ℝ) : Word n where
  I := x.I × y.I
  p := ShiftLaw.mix x.p y.p
  X ij := x.X ij.1 + a • y.X ij.2
  centered := by
    have h (i : x.I) : ∑ j, (x.p.prob i * y.p.prob j) • (x.X i + a • y.X j) =
        x.p.prob i • x.X i := by
      simp only [mul_smul, ← Finset.smul_sum, smul_add, Finset.sum_add_distrib,
        ← Finset.sum_smul, y.p.total, one_smul, smul_comm _ a, y.centered,
        smul_zero, add_zero]
    rw [Fintype.sum_prod_type]
    exact (Finset.sum_congr rfl fun i _ => h i).trans x.centered

theorem energy_nonneg : 0 ≤ x.energy :=
  Finset.sum_nonneg fun i _ => mul_nonneg (x.p.nonneg i) (sq_nonneg _)

theorem mean : (∫ i, x.X i ∂x.p.dist) = 0 := by
  rw [Entropy.Law.integral_dist, x.centered]

theorem energy_eq : x.energy = ∫ i, ‖x.X i‖ ^ 2 ∂x.p.dist := by
  rw [Entropy.Law.integral_dist]
  rfl

theorem H_eq (ht : 0 < t) :
    x.H t = 2 * Entropy.entropy x.p (ShiftLaw.units (√t) x.X) +
      n * log t - n * (1 + log (2 * π)) := by
  rw [H, ShiftLaw.scaledEntropy_eq (sqrt_pos.mpr ht), Real.log_sqrt ht.le]
  simp only [Space, finrank_euclideanSpace_fin]
  ring

theorem H_one : x.H 1 = 2 * Entropy.entropy x.p x.X - n * (1 + log (2 * π)) := by
  rw [x.H_eq one_pos]
  have hu : ShiftLaw.units 1 x.X = x.X := by ext i; simp [ShiftLaw.units]
  simp [hu]

end Word

/-- Sum of the two differences of total entropies in crossed units.
The clean observations exchange places when the two inequalities are added. -/
def raw (a b g : ℝ) (x y : Word n) :=
  ((x.join y a).H g - x.H 1) + ((y.join x b).H g - y.H 1)

/-- The energy penalty applies to the inputs after multiplication by √g. -/
def Φ (a b g α : ℝ) (x y : Word n) :=
  raw a b g x y - α * g * (x.energy + y.energy)

/-- The sum in physical output units. In the high-power arguments the
subtracted observation still uses the crossed input and unit noise. -/
def total (a b g : ℝ) (x y : Word n) :=
  raw a b g x y - 2 * n * log g

section Codes

variable (u v : User n)

def centeredInput (u : User n) (i : u.M) := u.X i - u.input.mean

/-- Subtract the uniform message mean before changing to crossed units.
The a priori constraint is on each original physical codeword. -/
def codeWord (g : ℝ) (u : User n) : Word n where
  I := u.M
  p := Smoothed.law (Fano.uniform u.M) id
  X i := √g • centeredInput u i
  centered := by
    have hh := u.input.centered_mean
    change (∫ i, centeredInput u i ∂Fano.uniform u.M) = 0 at hh
    rw [integral_fintype (Integrable.of_finite)] at hh
    simp only [Smoothed.law, Measure.map_id, smul_comm _ (√g), ← Finset.smul_sum, hh,
      smul_zero]

theorem code_energy (hn : 0 < n) (hg : 0 ≤ g) :
    (codeWord g u).energy = g * ((n : ℝ) * u.input.centered.power) := by
  have hn' : 0 < (n : ℝ) := by positivity
  rw [Input.power, mul_div_cancel₀ _ hn'.ne']
  change _ = g * ∫ i, ‖centeredInput u i‖ ^ 2 ∂Fano.uniform u.M
  rw [integral_fintype Integrable.of_finite, Finset.mul_sum]
  simp only [Word.energy, codeWord, Smoothed.law, Measure.map_id, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs, sq_sqrt hg, smul_eq_mul, mul_left_comm g]
  rfl

theorem code_energy_le (hn : 0 < n) (hg : 0 ≤ g) (hu : u.energy P) :
    (codeWord g u).energy ≤ n * (g * P) := by
  rw [code_energy u hn hg, mul_left_comm (n : ℝ)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (u.input.centered_power_le.trans (u.power_le hn hu)) (Nat.cast_nonneg _)) hg

private theorem product_law (g : ℝ) :
    ((codeWord g u).join (codeWord g v) a).p = Smoothed.law (u.messages v) id := by
  have ext {ι : Type} [Fintype ι] {p q : Entropy.Law ι}
      (h : ∀ i, p.prob i = q.prob i) : p = q := by
    cases p
    cases q
    simp only [Entropy.Law.mk.injEq]
    exact funext h
  apply ext
  rintro ⟨i, j⟩
  change u.M at i
  change v.M at j
  simp only [codeWord, Word.join, ShiftLaw.mix, Smoothed.law, User.messages, Measure.map_id]
  simp only [← Set.singleton_prod_singleton, measureReal_def, Measure.prod_prod, ENNReal.toReal_mul]

theorem code_output (a : ℝ) (hg : 0 < g) :
    ((codeWord g u).join (codeWord g v) a).H g =
      2 * Channel.output a u.input v.input true true +
        n * log g - n * (1 + log (2 * π)) := by
  let f := fun ij : u.M × v.M =>
    centeredInput u ij.1 + a • centeredInput v ij.2
  have h : ShiftLaw.units (√g) ((codeWord g u).join (codeWord g v) a).X = f := by
    funext ij
    change (√g)⁻¹ • (√g • centeredInput u ij.1 + a • (√g • centeredInput v ij.2)) = _
    rw [smul_comm a (√g), ← smul_add, inv_smul_smul₀ (sqrt_pos.mpr hg).ne']
  have hout : Channel.output a u.input.centered v.input.centered true true =
      Smoothed.entropy (u.messages v) f :=
    GaussianChannel.entropyGiven_indep (μ := u.messages v) (L := fun _ => ((), ()))
      measurable_const (measurable_of_finite f) (indepFun_const_right _ ((), ()))
  rw [Word.H_eq _ hg, h, product_law, ← output_centered, hout]
  exact congrArg (fun z => 2 * z + n * log g - n * (1 + log (2 * π)))
    (Smoothed.finite_entropy (μ := u.messages v) measurable_id f).symm

theorem code_clean (ha : a^2 = g) (hg : 0 < g) :
    (codeWord g v).H 1 = 2 * Channel.residual a u.input v.input -
      n * (1 + log (2 * π)) := by
  have hr : Channel.residual a u.input.centered v.input.centered =
      Smoothed.entropy (Fano.uniform v.M) (fun i => a • centeredInput v i) := by
    rw [residual_eq]
    exact GaussianChannel.entropyGiven_indep (μ := Fano.uniform v.M) (L := fun _ => ())
      measurable_const (measurable_of_finite (fun i => a • centeredInput v i))
      (indepFun_const_right _ ())
  rw [Word.H_one, ← residual_centered, hr]
  have h := PrivateComparison.scalar_entropy (codeWord g v).p (centeredInput v)
    ((sq_sqrt hg.le).trans ha.symm)
  exact congrArg (fun z => 2 * z - n * (1 + log (2 * π)))
    (h.trans (Smoothed.finite_entropy (μ := Fano.uniform v.M) measurable_id
      (fun i => a • centeredInput v i)).symm)

/-- At one receiver the decoder knows its own message in the subtracted
entropy. Only the interfering word remains, up to reflection. -/
theorem code_difference (ha : a^2 = g) (hg : 0 < g) :
    ((codeWord g u).join (codeWord g v) a).H g - (codeWord g v).H 1 =
      2 * u.messageInfo v a + n * log g := by
  rw [code_output u v a hg, code_clean u v ha hg, u.messageInfo_eq]
  ring

/-- The sum of both message informations, before applying Fano. -/
theorem code_total (ha : a^2 = g) (hb : b^2 = g) (hg : 0 < g) :
    total a b g (codeWord g u) (codeWord g v) = 2 * (u.messageInfo v a + v.messageInfo u b) := by
  unfold total raw
  linarith only [code_difference u v ha hg, code_difference v u hb hg]

private theorem decoder_bound (hn : 0 < n) {e : ℝ} (he : u.error v a ≤ e) :
    (n : ℝ) * (1 - e) * u.rate ≤ u.messageInfo v a + log 2 := by
  have hm := mul_le_mul_of_nonneg_right (sub_le_sub_left he 1)
    (log_nonneg (show (1:ℝ) ≤ Fintype.card u.M by exact_mod_cast Fintype.card_pos))
  rw [User.rate, mul_comm (n : ℝ), mul_assoc, mul_div_cancel₀ _ (by positivity : (n : ℝ) ≠ 0)]
  exact hm.trans (sub_le_iff_le_add.mp (u.information_bounds v a).1)

/-- The finite-length Fano bound with the actual joint error probability
and both binary entropy corrections. No energy constraint is needed. -/
theorem fano (hn : 0 < n) (ha : a^2 = g) (hb : b^2 = g) (hg : 0 < g) :
    2 * (n : ℝ) * (1 - error a b u v) * (u.rate + v.rate) ≤
      raw a b g (codeWord g u) (codeWord g v) - 2 * n * log g + 4 * log 2 := by
  rw [← total, code_total u v ha hb hg]
  linarith only [decoder_bound u v hn (first_le_error u v a b),
    decoder_bound v u hn (second_le_error u v a b)]

end Codes

/-- Every operational pair admits arbitrarily long centered finite
witnesses. The two energy bounds are separate and may both be zero. -/
theorem finite_pair (ha : a^2 = g) (hb : b^2 = g) (hg : 0 < g)
    {z : ℝ × ℝ} (hz : z ∈ region a b P Q) {ε : ℝ} (hε : 0 < ε) (N : ℕ) :
    ∃ n : ℕ, 0 < n ∧ N ≤ n ∧ ∃ x y : Word n,
      x.energy ≤ n * (g * P) ∧ y.energy ≤ n * (g * Q) ∧
      2 * n * (z.1 + z.2 - ε) ≤ total a b g x y := by
  obtain ⟨n, hn, hN, u, v, hu, hv, _, hr, hs, hI, hJ⟩ :=
    Pilot.exists_code_after hz (show 0 < ε / 3 by positivity) N
  refine ⟨n, hn, hN, _, _, code_energy_le u hn hg.le hu, code_energy_le v hn hg.le hv, ?_⟩
  have he : z.1 + z.2 - ε ≤ (u.messageInfo v a + v.messageInfo u b) / n := by
    rw [add_div]
    linarith only [hr, hs, hI, hJ]
  rw [code_total u v ha hb hg, mul_assoc]
  exact mul_le_mul_of_nonneg_left (by rw [mul_comm]; exact
    (le_div_iff₀ (by positivity : 0 < (n : ℝ))).mp he) zero_le_two

open Filter

/-- A uniform upper bound for centered finite inputs suffices. It may
start at any finite length, independently of the two alphabets. -/
theorem capacity_of_total_eventually (ha : a^2 = g) (hb : b^2 = g) (hg : 0 < g)
    (hP : 0 ≤ P) (hQ : 0 ≤ Q) {R : ℝ}
    (hword : ∀ᶠ n : ℕ in atTop, ∀ x y : Word n,
      x.energy ≤ n * (g * P) → y.energy ≤ n * (g * Q) →
      total a b g x y ≤ 2 * n * R) :
    sumCapacity a b P Q ≤ R := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 hword
  refine csSup_le ⟨_, (0,0), Operational.zero_mem a b hP hQ, rfl⟩ ?_
  rintro _ ⟨z, hz, rfl⟩
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨n, hn, hlarge, x, y, hx, hy, he⟩ := finite_pair ha hb hg hz hε N
  have ht := he.trans (hN n hlarge x y hx hy)
  exact sub_le_iff_le_add.mp ((mul_le_mul_iff_right₀ (by positivity : 0 < 2 * (n : ℝ))).mp ht)

/-- Converse with hard energy caps, in physical output units. -/
theorem capacity_of_total (ha : a^2 = g) (hb : b^2 = g) (hg : 0 < g)
    (hP : 0 ≤ P) (hQ : 0 ≤ Q) {R : ℝ}
    (hword : ∀ n : ℕ, 0 < n → ∀ x y : Word n,
      x.energy ≤ n * (g * P) → y.energy ≤ n * (g * Q) →
      total a b g x y ≤ 2 * n * R) :
    sumCapacity a b P Q ≤ R :=
  capacity_of_total_eventually ha hb hg hP hQ ((eventually_gt_atTop 0).mono hword)

/-- Converse with hard energy caps, in crossed output units. -/
theorem capacity_of_raw (ha : a^2 = g) (hb : b^2 = g) (hg : 0 < g)
    (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hword : ∀ n : ℕ, 0 < n → ∀ x y : Word n,
      x.energy ≤ n * (g * P) → y.energy ≤ n * (g * Q) →
      raw a b g x y ≤ n * w) :
    sumCapacity a b P Q ≤ -log g + w / 2 := by
  refine capacity_of_total ha hb hg hP hQ fun n hn x y hx hy => ?_
  unfold total
  linarith only [hword n hn x y hx hy]

/-- At fixed budgets, it suffices to prove a price bound on the same
two energy balls. The estimate can start at any finite dimension. -/
theorem price_budgets (ha : a^2 = g) (hb : b^2 = g) (hg : 0 < g)
    (hα : 0 ≤ α) (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hword : ∀ᶠ n : ℕ in atTop, ∀ x y : Word n,
      x.energy ≤ n * (g * P) → y.energy ≤ n * (g * Q) →
      Φ a b g α x y ≤ n * w) :
    sumCapacity a b P Q ≤ -log g + α * (g^2 * (P + Q) / 2) + w / 2 := by
  refine capacity_of_total_eventually ha hb hg hP hQ ?_
  filter_upwards [hword] with n hn
  intro x y hx hy
  have h := hn x y hx hy
  have hp := mul_le_mul_of_nonneg_left (add_le_add hx hy) (mul_nonneg hα hg.le)
  unfold Φ at h
  unfold total
  linarith only [h, hp]

/-- Equation (price) for the symmetric channel. The price test requires
only a dimension-uniform estimate for centered pairs of finite words. -/
theorem price (ha : a^2 = g) (hb : b^2 = g) (hg : 0 < g)
    (hα : 0 ≤ α) (hP : 0 ≤ P)
    (hword : ∀ n : ℕ, 0 < n → ∀ x y : Word n, Φ a b g α x y ≤ n * w) :
    sumCapacity a b P P ≤ -log g + α * (g^2 * P) + w / 2 := by
  rw [show g^2 * P = g^2 * (P + P) / 2 by ring]
  refine price_budgets ha hb hg hα hP hP ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact fun x y _ _ => hword n hn x y

open GaussianInputs InformationTheory
open scoped ENNReal

namespace Word

variable (x y : Word n) {q : ℝ}

/-- The distribution of a word plus independent noise of variance t. -/
def law (t : ℝ) :=
  ((x.p.dist.map x.X).prod (normal n t)).map (fun z => z.1 + z.2)

instance law_probability (t : ℝ) : IsProbabilityMeasure (x.law t) := by
  let : IsProbabilityMeasure (x.p.dist.map x.X) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_of_finite x.X).aemeasurable).mpr inferInstance
  exact (Measure.isProbabilityMeasure_map_iff
    (measurable_fst.add measurable_snd).aemeasurable).mpr inferInstance

/-- Twice the KL divergence from the centered Gaussian of variance q. -/
def D (t q : ℝ) := n * log q + (x.energy + n*t)/q - n - x.H t

theorem H_affine (ht : 0 < t) (hq : 0 < q) :
    x.H t ≤ n * log q + (x.energy + n*t)/q - n := by
  have h := ShiftLaw.scaledEntropy_cap x.p x.X (sqrt_pos.mpr ht) hq
  rw [sq_sqrt ht.le, log_mul (by positivity) hq.ne',
    log_mul (by positivity) (exp_pos 1).ne', log_exp] at h
  simp only [Space, finrank_euclideanSpace_fin] at h
  change 2 * ShiftLaw.scaledEntropy _ _ _ ≤ _ + (x.energy - _)/q at h
  unfold H
  refine (sub_le_sub h le_rfl).trans_eq ?_
  field_simp
  ring

theorem D_nonneg (ht : 0 < t) (hq : 0 < q) : 0 ≤ x.D t q :=
  sub_nonneg.mpr (x.H_affine ht hq)

theorem H_le (ht : 0 < t) (hq : 0 < q) (he : x.energy ≤ n * (q - t)) :
    x.H t ≤ n * log q := by
  have h : (x.energy + n*t)/q ≤ n := (div_le_iff₀ hq).mpr (by linarith only [he])
  linarith only [x.H_affine ht hq, h]

theorem energy_join (a : ℝ) : (x.join y a).energy = x.energy + a^2*y.energy := by
  have hi (i : x.I) : ∑ j, y.p.prob j * ⟪x.X i, y.X j⟫ = 0 := by
    simp_rw [← real_inner_smul_right, ← inner_sum, y.centered, inner_zero_right]
  have he (i : x.I) : ∑ j, y.p.prob j * ‖x.X i + a • y.X j‖^2 =
      ‖x.X i‖^2 + a^2 * y.energy := by
    have step (j : y.I) :
        y.p.prob j * ‖x.X i + a • y.X j‖^2 =
        y.p.prob j * ‖x.X i‖^2 + (2*a) * (y.p.prob j * ⟪x.X i, y.X j⟫) +
          a^2 * (y.p.prob j * ‖y.X j‖^2) := by
      rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      ring
    simp only [step, Finset.sum_add_distrib, ← Finset.sum_mul, y.p.total,
      one_mul, ← Finset.mul_sum, hi, mul_zero, add_zero, energy]
  change ∑ ij : x.I × y.I, (x.p.prob ij.1 * y.p.prob ij.2) *
    ‖x.X ij.1 + a • y.X ij.2‖^2 = _
  rw [Fintype.sum_prod_type]
  simp only [mul_assoc, ← Finset.mul_sum, he, mul_add, Finset.sum_add_distrib,
    ← Finset.sum_mul, x.p.total, one_mul, energy]

/-- Gaussian ceiling on either scaled channel output under equal budgets. -/
theorem H_join_le (ha : a^2 = g) (hg : 0 < g) (hP : 0 ≤ P)
    (hx : x.energy ≤ n*(g*P)) (hy : y.energy ≤ n*(g*P)) :
    (x.join y a).H g ≤ n * log (g * Six.H g P) := by
  apply (x.join y a).H_le hg (by unfold Six.H; positivity)
  rw [energy_join, ha]
  exact (add_le_add hx (mul_le_mul_of_nonneg_left hy hg.le)).trans_eq (by unfold Six.H; ring)

private theorem density_eq (z : x.I → Space n) :
    Smoothed.density x.p.dist z = Entropy.pdf x.p z := by
  funext u
  change _ = ∑ i, Entropy.atom x.p z i u
  simp only [GaussianBlock.atom_eq, Smoothed.density, Entropy.Law.integral_dist, smul_eq_mul]

theorem H_eq_smoothed (ht : 0 < t) :
    x.H t = 2 * Smoothed.entropy x.p.dist (ShiftLaw.units (√t) x.X) +
      n * log t - n * (1 + log (2 * π)) := by
  rw [x.H_eq ht, Smoothed.entropy, x.density_eq]
  rfl

theorem log_le_H (ht : 0 < t) : (n : ℝ) * log t ≤ x.H t := by
  have h : OutputDivergence.noise n ≤ Smoothed.entropy x.p.dist (ShiftLaw.units (√t) x.X) :=
    Smoothed.noise_le_entropy (measurable_of_finite _) Integrable.of_finite
  rw [OutputDivergence.noise_eq] at h
  rw [x.H_eq_smoothed ht]
  linarith only [h]

theorem law_eq (t : ℝ) :
    x.law t = (x.p.dist.prod (stdGaussian (Space n))).map
      (fun z => x.X z.1 + √t • z.2) := by
  have hm : Measurable (fun z : Space n => √t • z) := by fun_prop
  have hx := measurable_of_finite x.X
  have ha : Measurable (fun z : Space n × Space n => z.1 + z.2) := measurable_fst.add measurable_snd
  rw [law, normal, Measure.map_prod_map _ _ hx hm, Measure.map_map ha (hx.prodMap hm)]
  rfl

private theorem scale_kl (ht : 0 < t) (hq : 0 < q) :
    klDiv (x.law t) (normal n q) =
      klDiv ((x.p.dist.prod (stdGaussian (Space n))).map
        (fun z => ShiftLaw.units (√t) x.X z.1 + z.2)) (GaussianList.gaussian (Space n) (q/t)) := by
  have h := (sqrt_pos.mpr ht).ne'
  let e : Space n ≃ᵐ Space n :=
    ⟨⟨fun z => √t • z, fun z => (√t)⁻¹ • z,
      fun z => inv_smul_smul₀ h z, fun z => smul_inv_smul₀ h z⟩,
      measurable_id.const_smul _, measurable_id.const_smul _⟩
  have he : (normal n (q/t)).map e = normal n q := by
    have hh := (GaussianInputs.scale (n := n) (√t) (div_pos hq ht).le).map_eq
    rwa [sq_sqrt ht.le, mul_div_cancel₀ _ ht.ne'] at hh
  have hm : Measurable (fun z : x.I × Space n => ShiftLaw.units (√t) x.X z.1 + z.2) :=
    ((measurable_of_finite (ShiftLaw.units (√t) x.X)).comp measurable_fst).add measurable_snd
  rw [GaussianList.gaussian_eq_map _ (div_pos hq ht)]
  change _ = klDiv _ (normal n (q/t))
  rw [Channel.kl_rearrange _ (normal n (q/t)) e, he, Measure.map_map e.measurable hm, x.law_eq]
  congr 2
  funext z
  change _ = √t • ((√t)⁻¹ • x.X z.1 + z.2)
  rw [smul_add, smul_inv_smul₀ h]

private theorem unit_moment (ht : 0 < t) :
    let z := ShiftLaw.units (√t) x.X
    (∫ y, ‖y‖ ^ 2 ∂(x.p.dist.prod (stdGaussian (Space n))).map
      (fun w => z w.1 + w.2)) = (n : ℝ) + x.energy / t := by
  intro z
  rw [Smoothed.observation_law (measurable_of_finite z), x.density_eq]
  change (∫ y, ‖y‖ ^ 2 ∂InformationDerivative.output x.p z) = _
  rw [InformationDerivative.integral_output, (ShiftLaw.mixture_moment x.p z).2,
    show Module.finrank ℝ (Space n) = n by simp [Space], energy, Finset.sum_div]
  refine congrArg ((n : ℝ) + ·) (Finset.sum_congr rfl fun i _ => ?_)
  rw [show z i = (√t)⁻¹ • x.X i from rfl, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    inv_pow, sq_sqrt ht.le]
  ring

/-- Gaussian reference identity at arbitrary positive noise and reference
variances, in the same units as the entropy and energy of the word. -/
theorem D_kl (ht : 0 < t) (hq : 0 < q) :
    klDiv (x.law t) (normal n q) = ENNReal.ofReal (x.D t q / 2) := by
  have h := OutputDivergence.divergence (μ := x.p.dist)
    (measurable_of_finite (ShiftLaw.units (√t) x.X)) Integrable.of_finite (div_pos hq ht)
  obtain ⟨hf, he⟩ := h
  rw [x.scale_kl ht hq, ← ENNReal.ofReal_toReal hf, he]
  rw [x.unit_moment ht, show Module.finrank ℝ (Space n) = n by simp [Space],
    D, x.H_eq_smoothed ht, log_mul (by positivity) (div_pos hq ht).ne', log_div hq.ne' ht.ne']
  congr 1
  field_simp
  ring

theorem D_eq (ht : 0 < t) (hq : 0 < q) :
    x.D t q = 2 * (klDiv (x.law t) (normal n q)).toReal := by
  rw [x.D_kl ht hq, ENNReal.toReal_ofReal (div_nonneg (x.D_nonneg ht hq) zero_le_two)]
  ring

theorem kl_ne_top (ht : 0 < t) (hq : 0 < q) :
    klDiv (x.law t) (normal n q) ≠ ∞ := by
  rw [x.D_kl ht hq]
  exact ENNReal.ofReal_ne_top

theorem law_mean (t : ℝ) : (∫ y, y ∂x.law t) = 0 := by
  have hx : Integrable x.X x.p.dist := Integrable.of_finite
  have hz : Integrable (fun z : Space n => √t • z) (stdGaussian (Space n)) :=
    ((IsGaussian.memLp_two_id (μ := stdGaussian (Space n))).integrable (by norm_num)).fun_smul (√t)
  have hm : Measurable (fun z : x.I × Space n => x.X z.1 + √t • z.2) :=
    ((measurable_of_finite x.X).comp measurable_fst).add (measurable_snd.const_smul (√t))
  rw [x.law_eq, integral_map hm.aemeasurable (by fun_prop),
    integral_add (hx.comp_fst _) (hz.comp_snd _), integral_fun_fst x.X,
    integral_fun_snd (fun z : Space n => √t • z), x.mean, integral_smul,
    integral_id_stdGaussian, smul_zero, smul_zero, smul_zero, zero_add]

theorem law_integrable (t : ℝ) : Integrable (fun y => ‖y‖ ^ 2) (x.law t) := by
  have hm : Measurable (fun z : x.I × Space n => x.X z.1 + √t • z.2) :=
    ((measurable_of_finite x.X).comp measurable_fst).add (measurable_snd.const_smul (√t))
  rw [x.law_eq, integrable_map_measure (by fun_prop) hm.aemeasurable]
  apply (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp
  have hx : MemLp x.X 2 x.p.dist :=
    (memLp_two_iff_integrable_sq_norm (measurable_of_finite x.X).aestronglyMeasurable).mpr
      Integrable.of_finite
  have hz : MemLp id 2 (stdGaussian (Space n)) := IsGaussian.memLp_two_id
  exact (hx.comp_measurePreserving measurePreserving_fst).add
    ((hz.comp_measurePreserving measurePreserving_snd).const_smul (√t))

/-- The reference second moment still holds at variance zero. -/
theorem law_moment (ht : 0 ≤ t) :
    (∫ y, ‖y‖ ^ 2 ∂x.law t) = x.energy + n * t := by
  have hx : Integrable x.X x.p.dist := Integrable.of_finite
  have hz : Integrable id (stdGaussian (Space n)) :=
    IsGaussian.memLp_two_id.integrable (by norm_num)
  have hy : Integrable (fun z : Space n => ‖z‖^2) (stdGaussian (Space n)) :=
    (memLp_two_iff_integrable_sq_norm measurable_id.aestronglyMeasurable).mp
      IsGaussian.memLp_two_id
  have hm : Measurable (fun z : x.I × Space n => x.X z.1 + √t • z.2) :=
    ((measurable_of_finite x.X).comp measurable_fst).add (measurable_snd.const_smul (√t))
  have hc : Integrable (fun z => ⟪x.X z.1, z.2⟫)
      (x.p.dist.prod (stdGaussian (Space n))) :=
    hx.op_fst_snd (by fun_prop) ⟨1, fun p q => by
      simpa only [one_mul] using norm_inner_le_norm (𝕜 := ℝ) p q⟩ hz
  have he : (∫ z, ⟪x.X z.1, z.2⟫ ∂x.p.dist.prod (stdGaussian (Space n))) = 0 := by
    exact (integral_prod_bilin (innerSL ℝ) hx hz).trans (by rw [x.mean]; simp)
  have hi : Integrable (fun i => ‖x.X i‖ ^ 2) x.p.dist := Integrable.of_finite
  rw [x.law_eq, integral_map hm.aemeasurable (by fun_prop)]
  simp_rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, sq_sqrt ht,
    real_inner_smul_right, ← mul_assoc (2 : ℝ)]
  rw [integral_add ((hi.comp_fst _).fun_add (hc.const_mul _)) ((hy.comp_snd _).const_mul _),
    integral_add (hi.comp_fst _) (hc.const_mul _), integral_const_mul, he, integral_const_mul,
    integral_fun_fst (fun i => ‖x.X i‖^2), integral_fun_snd (fun z : Space n => ‖z‖^2),
    MarkFisher.second, x.energy_eq]
  simp [Space, mul_comm]

end Word

end Six
