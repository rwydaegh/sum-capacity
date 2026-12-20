import Letters.GaussianBlock
import Letters.LabelBalance
import Letters.TargetUpper
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing

/-!
# Private rates for independent finite inputs at a fixed pair of labels

Append an observation, then project onto each unit column. Data processing
applied twice bounds the receiver's information by the joint information
less the interference-only increment. The information derivative then lets
us reduce the inner product of the columns.
-/

noncomputable section

namespace Letters.PrivateComparison

open MeasureTheory ProbabilityTheory InformationTheory Entropy InformationDerivative
open GaussianBlock TwoObservations Real
open scoped ENNReal

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {n : ℕ}
    (p : Law ι) (q : Law κ)

/-- Doubled private advantage per coordinate. -/
def gain (X : ι → V n) (Y : κ → V n) (a b : ℝ) :=
  2 / (n : ℝ) * (entropy (ShiftLaw.mix p q) (fun ij => X ij.1 + a • Y ij.2) -
    entropy q (a • Y) - (entropy p (b • X) - entropy p (0 : ι → V n)))

section Processing

variable {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    (x : ι → E) (z : κ → E)


open ShiftLaw
open Finset

private def signals (i : ι × κ) := x i.1 + z i.2
private def fixed (i : ι) (j : ι × κ) := x i + z j.2

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem density_signals (y : E) :
    pdf (mix p q) (signals x z) y = ∑ i, p.prob i * pdf q z (y - x i) := by
  have he : signals x z = clouds z x 1 := funext fun i => by
    rw [signals, clouds, one_smul, add_comm]
  rw [he, ← avg_eq_pdf, avg]
  simp only [ShiftLaw.row, one_smul]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem density_fixed (i : ι) (y : E) :
    pdf (mix p q) (fixed x z i) y = pdf q z (y - x i) := by
  have h := density_signals p q (fun _ => x i) z y
  rw [← sum_mul, p.total, one_mul] at h
  exact h

private theorem fixed_entropy (i : ι) :
    entropy (mix p q) (fixed x z i) = entropy q z := by
  simp only [entropy, Entropy.loss, density_fixed]
  exact integral_sub_right_eq_self (fun y => pdf q z y * Entropy.loss q z y) (x i)

private theorem repeated_entropy :
    entropy (mix p q) (fun ij => z ij.2) = entropy q z := by
  have he : signals (fun _ : ι => (0 : E)) z = fun ij => z ij.2 := by
    funext ij
    simp [signals]
  rw [← he]
  simp only [entropy, Entropy.loss, density_signals, sub_zero, ← sum_mul, p.total, one_mul]

omit [FiniteDimensional ℝ E] in
private theorem pdf_meas :
    Measurable (pdf p x) := by
  apply Continuous.measurable
  change Continuous (fun y => ∑ i, atom p x i y)
  exact continuous_finsetSum _ fun i _ => by unfold atom Score.component; fun_prop

private theorem relative (x' : ι → E) :
    klDiv (output p x) (output p x') ≠ ∞ ∧
      (klDiv (output p x) (output p x')).toReal = cross p x x' - entropy p x := by
  let : IsProbabilityMeasure (output p x) := output_probability _ _
  let : IsProbabilityMeasure (output p x') := output_probability _ _
  have hi (u : ι → E) : Integrable (Entropy.loss p u) (output p x) :=
    (integrable_output p x _).mpr (integrable_pdf_loss _ _ _)
  have he := Smoothed.kl_of_densities (B := volume) (J := output p x) (R := output p x')
    (pdf_meas p x) (pdf_meas p x') (pdf_pos _ _) (pdf_pos _ _) rfl rfl (hi x) (hi x')
  rw [integral_output, integral_output] at he
  exact he

private theorem expected_cross :
    ∑ i, p.prob i * cross (mix p q) (fixed x z i) (signals x z) =
      entropy (mix p q) (signals x z) := by
  unfold cross
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum _ (fun i _ =>
    (integrable_pdf_loss (mix p q) (fixed x z i) (signals x z)).const_mul (p.prob i))]
  unfold entropy
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [density_fixed, ← mul_assoc, ← sum_mul, density_signals]

private theorem increment :
    entropy (mix p q) (signals x z) - entropy q z =
      ∑ i, p.prob i * (klDiv (output (mix p q) (fixed x z i))
        (output (mix p q) (signals x z))).toReal := by
  simp_rw [(relative (mix p q) (fixed x z _) (signals x z)).2, fixed_entropy,
    mul_sub, sum_sub_distrib, expected_cross, ← sum_mul, p.total, one_mul]

/-- If a linear observation preserves standard Gaussian noise, processing
the output through it cannot increase the information about the first
word. The second word is independent and stays undisclosed. -/
theorem projection {f : E → F} (hm : Measurable f) (ha : ∀ u v, f (u + v) = f u + f v)
    (hg : (stdGaussian E).map f = stdGaussian F) :
    entropy (mix p q) (fun ij => f (x ij.1) + f (z ij.2)) - entropy q (f ∘ z) ≤
      entropy (mix p q) (fun ij => x ij.1 + z ij.2) - entropy q z := by
  change entropy (mix p q) (signals (f ∘ x) (f ∘ z)) - _ ≤
    entropy (mix p q) (signals x z) - _
  rw [increment, increment]
  refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (p.nonneg i)
  let μ := output (mix p q) (fixed x z i)
  let ν := output (mix p q) (signals x z)
  let : IsProbabilityMeasure μ := output_probability _ _
  let : IsProbabilityMeasure ν := output_probability _ _
  have h := klDiv_map_le μ ν hm
  have hs : f ∘ signals x z = signals (f ∘ x) (f ∘ z) :=
    funext fun ij => ha (x ij.1) (z ij.2)
  have hf : f ∘ fixed x z i = fixed (f ∘ x) (f ∘ z) i :=
    funext fun ij => ha (x i) (z ij.2)
  unfold μ ν at h
  rw [map_gaussian _ _ hm ha hg, map_gaussian _ _ hm ha hg, hs, hf] at h
  exact ENNReal.toReal_mono (relative _ _ _).1 h


private theorem first_entropy :
    entropy (mix p q) (fun ij => x ij.1) = entropy p x := by
  have he : pdf (mix p q) (fun ij => x ij.1) = pdf p x := by
    funext y
    change (∑ ij, atom (mix p q) (fun ij => x ij.1) ij y) = ∑ i, atom p x i y
    simp only [Fintype.sum_prod_type, GaussianBlock.atom_eq, mix, ← sum_mul,
      ← mul_sum, q.total, mul_one]
  simp only [entropy, Entropy.loss, he]

theorem entropy_zero :
    entropy p (0 : ι → E) = entropy q (0 : κ → E) :=
  (first_entropy p q (0 : ι → E)).symm.trans (repeated_entropy p q 0)

/-- Project an observation of one finite word, with no second word. -/
theorem projection_single {f : E → F} (hm : Measurable f) (ha : ∀ u v, f (u + v) = f u + f v)
    (hg : (stdGaussian E).map f = stdGaussian F) :
    entropy p (f ∘ x) - entropy p (0 : ι → F) ≤
      entropy p x - entropy p (0 : ι → E) := by
  have he : f 0 = 0 := by
    have hh := ha 0 0
    rw [add_zero] at hh
    exact (add_left_cancel (show f 0 + f 0 = f 0 + 0 by rw [← hh, add_zero]))
  have h := projection p p x (0 : ι → E) hm ha hg
  have hz : f ∘ (0 : ι → E) = 0 := funext fun _ => he
  simp only [hz, Pi.zero_apply, he, add_zero] at h
  rw [first_entropy p p (fun i => f (x i)), first_entropy] at h
  exact h

end Processing

section Appended

open ShiftLaw

variable (A : ι → V n) (B : κ → V n)

omit [Fintype ι] [Fintype κ] in
private theorem blocks_eq (r : ℝ) :
    blocks (fun i => ⇑(A i)) (fun j => ⇑(B j)) (1 + r, 1 - r) =
      fun ij => embed (c r) (d r) (A ij.1) + embed (c r) (-(d r)) (B ij.2) := by
  funext ij
  ext j
  cases j <;> simp [blocks, embed, c, d] <;> ring

/-- The extra observation is free to discard. Projecting the appended
observation on the first column gives the actual receiver. Projecting on
the second column after the first word is known gives a clean observation
of the second word. Both projections preserve standard Gaussian noise. -/
theorem appended {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    entropy (mix p q) (fun ij => A ij.1 + r • B ij.2) - entropy q (r • B) +
      (entropy q B - entropy q (0 : κ → V n)) ≤
        path (joint p q (fun i => ⇑(A i)) (fun j => ⇑(B j))) r := by
  have h := (rotation hr).1
  have h' : c r ^ 2 + (-d r)^2 = 1 := by rw [neg_sq, h]
  have hr' : c r * c r + d r * -d r = r := by
    unfold c d
    rw [← sq, mul_neg, ← sq, div_pow, div_pow, sq_sqrt (by linarith [hr.1]),
      sq_sqrt (by norm_num), sq_sqrt (sub_nonneg.mpr hr.2)]
    ring
  let X := embed (c r) (d r) ∘ A
  let Y := embed (c r) (-d r) ∘ B
  have hx (i : ι) : project (c r) (d r) (X i) = A i := by
    unfold X
    rw [Function.comp_apply, project_embed, ← sq, ← sq, h, one_smul]
  have hy (j : κ) : project (c r) (d r) (Y j) = r • B j := by
    unfold Y
    rw [Function.comp_apply, project_embed, hr']
  have hb : project (c r) (-d r) ∘ Y = B := by
    funext i
    unfold Y
    rw [Function.comp_apply, Function.comp_apply, project_embed, ← sq, ← sq, h', one_smul]
  have ha := projection p q X Y (measurable_project _ _) (project_add _ _) (gaussian h)
  have hc := projection_single q Y (measurable_project _ _) (project_add _ _) (gaussian h')
  have hz : project (c r) (d r) ∘ Y = r • B := funext hy
  rw [hb] at hc
  simp only [hz, hx, hy] at ha
  rw [path, joint, blocks_eq, entropy_zero (mix p q) q]
  change _ ≤ entropy (mix p q) (fun ij => X ij.1 + Y ij.2) - entropy q _
  linarith only [ha, hc]

end Appended



section Comparison

open ShiftLaw Finset

variable (X : ι → V n) (Y : κ → V n)

theorem scalar_entropy {b c : ℝ} (hb : b ^ 2 = c ^ 2) :
    entropy p (b • X) = entropy p (c • X) := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hb with rfl | rfl
  · rfl
  have he (y : V n) : pdf p ((-c) • X) (-y) = pdf p (c • X) y := by
    change (∑ i, atom p ((-c) • X) i (-y)) = ∑ i, atom p (c • X) i y
    refine sum_congr rfl fun i _ => ?_
    rw [GaussianBlock.atom_eq, GaussianBlock.atom_eq, Pi.smul_apply, Pi.smul_apply, neg_smul,
      show -y - -(c • X i) = -(y - c • X i) by abel]
    simp only [GaussianList.pdf, norm_neg]
  unfold entropy Entropy.loss
  rw [← integral_neg_eq_self]
  simp_rw [he]

private theorem root_conditions {g : ℝ} (hg : 1 / 4 ≤ g) (hg' : g ≤ 1) :
    0 < √g ∧ 0 < √(√g) ∧ √(√g) ∈ Set.Icc (0 : ℝ) 1 ∧
    √(1 - √g) ∈ Set.Ico (0 : ℝ) 1 ∧ √(1 - √g) ≤ √(√g) ∧
      1 - √(1 - √g) ^ 2 = √g := by
  have hs : 0 < √g := sqrt_pos.mpr (by linarith)
  have he := sq_sqrt (show 0 ≤ g by linarith)
  have h₁ : √g ≤ 1 := by nlinarith
  have h₂ : 1 / 2 ≤ √g := by nlinarith
  have ht := sq_sqrt (sub_nonneg.mpr h₁)
  refine ⟨hs, sqrt_pos.mpr hs, ⟨sqrt_nonneg _, ?_⟩, ⟨sqrt_nonneg _, ?_⟩, ?_, ?_⟩
  · nlinarith [sq_sqrt hs.le]
  · nlinarith
  · exact sqrt_le_sqrt (by linarith)
  · linarith

/-- The gap at the reduced correlation. This quantity is shared between
the two orders. The entropy comparison below keeps it explicit. -/
def shared (a g : ℝ) :=
  information p X (√g) + information q ((a / √(√g)) • Y) (√g) -
    (n : ℝ) / 2 * log (√g) -
    path (joint p q (fun i => ⇑(X i)) (fun j => ⇑(((a / √(√g)) • Y) j))) (√(1 - √g))

private def correction (g : ℝ) :=
  information p X (√g) - information p X g

theorem ordered {a b g : ℝ} (ha : a^2 = g) (hb : b^2 = g)
    (hg : 1/4 ≤ g) (hg' : g ≤ 1) :
    gain p q X Y a b + 2 / (n : ℝ) * shared p q X Y a g ≤
      2 / (n : ℝ) * (correction p X g - correction q Y g - (n : ℝ)/2 * log (√g)) := by
  obtain ⟨hs, hr, h₁, ht, hle, _⟩ := root_conditions hg hg'
  let r := √(√g)
  let B := (a / r) • Y
  have hB : r • B = a • Y := by
    unfold B
    rw [smul_smul, mul_div_cancel₀ _ hr.ne']
  have hp := appended p q X B h₁
  have hi (j : κ) : √(√g) • B j = a • Y j := congrFun hB j
  rw [hB] at hp
  simp_rw [hi] at hp
  have hu := path_antitone (joint_immse p q (fun i => ⇑(X i)) (fun j => ⇑(B j)))
    (show √(1 - √g) ∈ Set.Icc (0 : ℝ) 1 from ⟨ht.1, ht.2.le⟩) h₁ hle
  have hv : entropy q B = entropy q (r • Y) := by
    apply scalar_entropy
    rw [div_pow, ha, sq_sqrt hs.le]
    exact (div_eq_iff hs.ne').mpr (by rw [← sq, sq_sqrt (by linarith : 0 ≤ g)])
  have hw : entropy p (b • X) = entropy p (√g • X) :=
    scalar_entropy p X (hb.trans (sq_sqrt (by linarith : 0 ≤ g)).symm)
  have hy : entropy q (a • Y) = entropy q (√g • Y) :=
    scalar_entropy q Y (ha.trans (sq_sqrt (by linarith : 0 ≤ g)).symm)
  have h := mul_le_mul_of_nonneg_left (hp.trans hu) (by positivity : 0 ≤ 2 / (n : ℝ))
  rw [hv, hy] at h
  unfold gain shared correction information
  rw [hw, show √(√g) • ((a / √(√g)) • Y) = a • Y from hB, hy]
  unfold B r at h
  linarith only [h]

theorem comparison {a b g : ℝ} (ha : a^2 = g) (hb : b^2 = g)
    (hg : 1/4 ≤ g) (hg' : g ≤ 1) (hn : 0 < n) :
    gain p q X Y a b + gain q p Y X b a +
      2 / (n : ℝ) * (shared p q X Y a g + shared q p Y X b g) ≤ Price.L g := by
  have h := add_le_add (ordered p q X Y ha hb hg hg') (ordered q p Y X hb ha hg hg')
  have hh : 2 / (n : ℝ) * (-(n : ℝ) * log (√g)) = Price.L g := by
    have hg₀ : 0 ≤ g := by linarith
    have hn' : 0 < (n : ℝ) := by positivity
    rw [Real.log_sqrt hg₀, Price.L]
    field_simp
  linarith only [h, hh]



theorem gap_nonneg_of_shared {a b g : ℝ} (ha : a^2 = g) (hb : b^2 = g)
    (hg : 1/4 ≤ g) (hg' : g ≤ 1) (hn : 0 < n)
    (h₁ : 0 ≤ shared p q X Y a g) (h₂ : 0 ≤ shared q p Y X b g) :
    gain p q X Y a b + gain q p Y X b a ≤ Price.L g :=
  le_trans (le_add_of_nonneg_right (mul_nonneg (by positivity) (add_nonneg h₁ h₂)))
    (comparison p q X Y ha hb hg hg' hn)


theorem shared_nonneg {a g : ℝ} (hg : 1/4 ≤ g) (hg' : g ≤ 1) :
    0 ≤ shared p q X Y a g := by
  obtain ⟨_, _, _, ht, _, he⟩ := root_conditions hg hg'
  have hu := TargetUpper.upper p q X ((a / √(√g)) • Y) ht
  rw [he] at hu
  exact sub_nonneg.mpr hu

/-- The private sum bound at a fixed pair of labels. It holds for both
cross-link signs and allows arbitrary finite alphabets and zero masses. -/
theorem gap_nonneg {a b g : ℝ} (ha : a^2 = g) (hb : b^2 = g)
    (hg : 1/4 ≤ g) (hg' : g ≤ 1) (hn : 0 < n) :
    gain p q X Y a b + gain q p Y X b a ≤ Price.L g :=
  gap_nonneg_of_shared p q X Y ha hb hg hg' hn
    (shared_nonneg _ _ _ _ hg hg') (shared_nonneg _ _ _ _ hg hg')

end Comparison



section General

open ShiftLaw

private theorem noise_entropy (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    entropy p (0 : ι → E) =
      (Module.finrank ℝ E : ℝ) / 2 * (1 + log (2 * Real.pi * 1)) := by
  have he (y : E) : pdf p (0 : ι → E) y = GaussianList.pdf 1 y := by
    change (∑ i, atom p (0 : ι → E) i y) = _
    simp only [GaussianBlock.atom_eq, Pi.zero_apply, sub_zero, ← Finset.sum_mul, p.total, one_mul]
  simp only [entropy, Entropy.loss, he]
  exact GaussianChannel.gaussian_entropy E one_pos

private theorem noise_double :
    entropy (mix p q) (0 : ι × κ → Pair.Space n) =
      2 * entropy p (0 : ι → V n) := by
  rw [noise_entropy, noise_entropy]
  simp only [Pair.Space, V, finrank_euclideanSpace, Fintype.card_sum, Fintype.card_fin,
    Nat.cast_add]
  ring

variable {g y a b : ℝ}

private theorem precision_first (hg : 1/4 ≤ g) (hy : 0 ≤ y) (hy' : y ≤ Price.L g / 2) :
    exp (TwoObservations.z g y) * g = 1 - target g y ^ 2 := by
  have hx : 0 ≤ TwoObservations.x g y := by unfold TwoObservations.x; linarith
  rw [target_gap hx]
  have hg' : 0 < g := by linarith
  nth_rw 2 [← exp_log hg']
  rw [← exp_add]
  congr 1
  unfold TwoObservations.z TwoObservations.x Price.L
  ring

private theorem precision_second (ha : a ^ 2 = g) (hy : 0 ≤ y)
    (hy' : y ≤ Price.L g / 2) :
    (1 - target g y ^ 2) * (a / initial g y) ^ 2 = exp (-(2 * y)) * g := by
  have hx : 0 ≤ TwoObservations.x g y := by unfold TwoObservations.x; linarith
  rw [target_gap hx, div_pow, ha, initial_sq, ← mul_div_assoc, mul_comm _ g,
    mul_div_assoc, ← exp_sub,
    show -(TwoObservations.x g y) - -(TwoObservations.z g y) = -(2*y) by
      unfold TwoObservations.x TwoObservations.z; ring, mul_comm]

private theorem precision_given (ha : a ^ 2 = g) :
    (a / initial g y) ^ 2 = exp (TwoObservations.z g y) * g := by
  rw [div_pow, ha, initial_sq, exp_neg, div_inv_eq_mul, mul_comm]

variable {I J : Type} [Fintype I] [Fintype J] [MeasurableSpace I] [MeasurableSpace J]
    [MeasurableSingletonClass I] [MeasurableSingletonClass J]
    (P : Law I) (Q : Law J) (A : I → V n) (B : J → V n)

omit [MeasurableSpace I] [MeasurableSingletonClass I] in
private theorem normalized_info (hg : 1/4 ≤ g) {s v : ℝ} (hs : 0 ≤ s)
    (hv : v ^ 2 = s * g) :
    information P (√g • A) s = entropy P (v • A) - entropy P (0 : I → V n) := by
  rw [information, smul_smul]
  refine congrArg (· - _) (scalar_entropy _ _ ?_)
  rw [mul_pow, sq_sqrt hs, sq_sqrt (by linarith : 0 ≤ g), hv]

omit [MeasurableSpace I] [MeasurableSingletonClass I] in
private theorem normalized_first (hg : 1/4 ≤ g) (hy : 0 ≤ y) (hy' : y ≤ Price.L g / 2) :
    information P (√g • A) (exp (TwoObservations.z g y)) =
      information P A (1 - target g y ^ 2) := by
  apply normalized_info P A hg (exp_pos _).le
  rw [← precision_first hg hy hy', sq_sqrt (mul_nonneg (exp_pos _).le (by linarith))]

omit [MeasurableSpace J] [MeasurableSingletonClass J] in
private theorem normalized_second (ha : a ^ 2 = g) (hg : 1/4 ≤ g)
    (hy : 0 ≤ y) (hy' : y ≤ Price.L g / 2) :
    information Q (√g • B) (exp (-(2*y))) =
      information Q ((a / initial g y) • B) (1 - target g y ^ 2) := by
  unfold information
  rw [smul_smul, smul_smul]
  refine congrArg (· - _) (scalar_entropy _ _ ?_)
  have hx : 0 ≤ TwoObservations.x g y := by unfold TwoObservations.x; linarith
  rw [mul_pow, mul_pow, sq_sqrt (exp_pos _).le, sq_sqrt (by linarith : 0 ≤ g),
    sq_sqrt (by rw [target_gap hx]; exact (exp_pos _).le),
    precision_second ha hy hy']

/-- The conditional joint information with both words scaled as in
the appended observation. -/
def jointAt (a g y : ℝ) :=
  joint P Q (fun i => ⇑(A i)) (fun j => ⇑(((a / initial g y) • B) j))

/-- The entropy gap of the normalized, correlated outputs at the reduced
inner product. The logarithm is the Gaussian noise determinant correction. -/
def sharedAt (a g y : ℝ) :=
  information P A (1 - target g y ^ 2) +
    information Q ((a / initial g y) • B) (1 - target g y ^ 2) -
    (n : ℝ)/2 * log (1 - target g y ^ 2) - path (jointAt P Q A B a g y) (target g y)





/-- Differential entropies in the original variance units. At a fixed
pair of labels all three label entropies vanish. The last terms implement
the two scalar changes of units and the joint Jacobian. -/
def entropyTable (a g y : ℝ) : Entropies :=
  let m := inverse g y (a / √g)
  let r := target g y
  let D := (a / initial g y) • B
  { label₁ := 0, label₂ := 0, labels := 0
    standard := entropy P (0 : I → V n)
    out₁ := entropy P (√(1 - r ^ 2) • A) + (n : ℝ)/2 * log m.var₁
    out₂ := entropy Q (√(1 - r ^ 2) • D) + (n : ℝ)/2 * log m.var₂
    outputs := entropy (mix P Q) (blocks (fun i => ⇑(A i)) (fun j => ⇑(D j)) (1+r,1-r)) +
      (n : ℝ)/2 * log m.detCov }

def privateProfile (g : ℝ) (hn : 0 < (n : ℝ)) :=
  InformationDerivative.profile P (√g • A) hn

theorem additive (ha : a ^ 2 = g) (hg : 1 / 4 ≤ g) (hy : 0 ≤ y)
    (hy' : y ≤ Price.L g / 2) (hn : 0 < (n : ℝ)) :
    Additive (privateProfile P A g hn) (privateProfile Q B g hn)
      (inverse g y (a / √g)) (path (jointAt P Q A B a g y) (target g y))
      (entropyTable P Q A B a g y) := by
  have hx : 0 ≤ TwoObservations.x g y := by unfold TwoObservations.x; linarith
  have hs : (a / √g) ^ 2 = 1 := by
    rw [div_pow, ha, sq_sqrt (by linarith : 0 ≤ g), div_self (by linarith)]
  obtain ⟨h₁, h₂, _, _⟩ := inverse_covariance hx hs
  constructor
  · simp [entropyTable]
  · rw [h₁, ← exp_neg, neg_neg]
    change information P (√g • A) _ = _
    rw [normalized_first P A hg hy hy']
    simp only [information, entropyTable, TwoObservations.gaussian, h₁]
    ring
  · rw [h₂, ← exp_neg]
    change information Q (√g • B) _ = _
    rw [normalized_second Q B ha hg hy hy']
    simp only [information, entropyTable, TwoObservations.gaussian, h₂]
    rw [entropy_zero Q P]
    ring
  · simp only [path, jointAt, joint, entropyTable, TwoObservations.gaussian, noise_double]
    ring

theorem measured (ha : a ^ 2 = g) (hg : 1 / 4 ≤ g) (hy : 0 ≤ y)
    (hy' : y ≤ Price.L g / 2) (hn : 0 < (n : ℝ)) :
    sharedAt P Q A B a g y = TwoObservations.shared (entropyTable P Q A B a g y) := by
  have hx : 0 ≤ TwoObservations.x g y := by unfold TwoObservations.x; linarith
  have hs : (a / √g) ^ 2 = 1 := by
    rw [div_pow, ha, sq_sqrt (by linarith : 0 ≤ g), div_self (by linarith)]
  have he := joint_information hx hs (additive P Q A B ha hg hy hy' hn)
  change _ = information P (√g • A) _ + information Q (√g • B) _ + _ - _ at he
  rw [normalized_first P A hg hy hy', normalized_second Q B ha hg hy hy'] at he
  have hl : log (1 - target g y ^ 2) = -TwoObservations.x g y := by
    rw [target_gap hx, log_exp]
  rw [sharedAt, hl, he]
  ring

omit [MeasurableSpace I] [MeasurableSingletonClass I]
  [MeasurableSpace J] [MeasurableSingletonClass J] in
theorem sharedAt_nonneg (hg : 1/4 ≤ g) (hy : 0 ≤ y) (hy' : y ≤ Price.L g / 2) :
    0 ≤ sharedAt P Q A B a g y :=
  sub_nonneg.mpr (TargetUpper.upper P Q A ((a / initial g y) • B)
    (TwoObservations.range hg hy hy').1)



def own (a : ℝ) :=
  entropy (mix P Q) (fun ij => A ij.1 + a • B ij.2) - entropy Q (a • B)

def extra (a g y : ℝ) :=
  path (jointAt P Q A B a g y) (initial g y) -
    (own P Q A B a + information Q (√g • B) (exp (TwoObservations.z g y)))

omit [MeasurableSpace I] [MeasurableSingletonClass I]
  [MeasurableSpace J] [MeasurableSingletonClass J] in
theorem extra_nonneg (ha : a ^ 2 = g) (hg : 1 / 4 ≤ g)
    (hy : 0 ≤ y) (hy' : y ≤ Price.L g / 2) :
    0 ≤ extra P Q A B a g y := by
  let D := (a / initial g y) • B
  have he : initial g y • D = a • B := by
    unfold D
    rw [smul_smul, mul_div_cancel₀ _ (show initial g y ≠ 0 from (exp_pos _).ne')]
  have hi (j : J) : initial g y • D j = a • B j := congrFun he j
  have hh := appended P Q A D (TwoObservations.range hg hy hy').2.1
  simp_rw [he, hi] at hh
  rw [extra, normalized_info Q B hg (exp_pos _).le (precision_given ha)]
  exact sub_nonneg.mpr hh

/-- All the data for one order of the comparison. The extra observation
has a nonnegative information increment by the two projections above.
Every information function in the order is defined by a finite Gaussian
mixture, including at the singular endpoint of the rotation. -/
def order (ha : a ^ 2 = g) (hb : b ^ 2 = g) (hg : 1 / 4 ≤ g)
    (hy : 0 ≤ y) (hy' : y ≤ Price.L g / 2) (hn : 0 < (n : ℝ)) :
    Order (privateProfile P A g hn) (privateProfile Q B g hn) g y
      (gain P Q A B a b) (sharedAt P Q A B a g y) where
  σ := a / √g
  sign := by rw [div_pow, ha, sq_sqrt (by linarith : 0 ≤ g), div_self (by linarith)]
  J := jointAt P Q A B a g y
  immse := joint_immse _ _ _ _
  own := own P Q A B a
  extra := extra P Q A B a g y
  extra_nonneg := extra_nonneg P Q A B ha hg hy hy'
  advantage := by
    change gain P Q A B a b = 2 / (n : ℝ) * (own P Q A B a - information P (√g • A) 1)
    rw [normalized_info P A hg zero_le_one (show b ^ 2 = 1 * g by rw [one_mul, hb])]
    rfl
  chain := by
    rw [conditionalPrecision_eq _ (TwoObservations.range hg hy hy').2.1]
    change _ = _ + information Q (√g • B) _
    unfold extra
    ring
  entropy := entropyTable P Q A B a g y
  additive := additive P Q A B ha hg hy hy' hn
  measured := measured P Q A B ha hg hy hy' hn

/-- Comparison with two observations for every point in the full interval,
with no derivative, continuity, data-processing, or entropy hypotheses. -/
theorem comparison_at (ha : a ^ 2 = g) (hb : b ^ 2 = g) (hg : 1 / 4 ≤ g)
    (hy : 0 ≤ y) (hy' : y ≤ Price.L g / 2) (hn : 0 < (n : ℝ)) :
    2 / (n : ℝ) * (sharedAt P Q A B a g y + sharedAt Q P B A b g y) ≤
      Price.L g - gain P Q A B a b - gain Q P B A b a +
        ∫ s in (0 : ℝ)..(2*y), TwoObservations.q (privateProfile P A g hn)
          (privateProfile Q B g hn) s :=
  TwoObservations.comparison hn hg hy hy' (order P Q A B ha hb hg hy hy' hn)
    (order Q P B A hb ha hg hy hy' hn)

end General



/-- The extra term in each direction is the mutual information
between the projected outputs. -/
theorem shared_kl (X : ι → V n) (Y : κ → V n) (a : ℝ) {g : ℝ}
    (hg : 1/4 ≤ g) (hg' : g ≤ 1) :
    let μ := TargetUpper.observed p q X ((a / √(√g)) • Y) (√(1 - √g))
    klDiv μ (μ.fst.prod μ.snd) ≠ ∞ ∧
      (klDiv μ (μ.fst.prod μ.snd)).toReal = shared p q X Y a g := by
  obtain ⟨_, _, _, ht, _, he⟩ := root_conditions hg hg'
  have hu := TargetUpper.exact_kl p q X ((a / √(√g)) • Y) ht
  dsimp only at hu
  rw [he] at hu
  exact hu

theorem sharedAt_kl {I J : Type} [Fintype I] [Fintype J] (P : Law I) (Q : Law J)
    (X : I → V n) (Y : J → V n) (a : ℝ) {g y : ℝ}
    (hg : 1/4 ≤ g) (hy : 0 ≤ y) (hy' : y ≤ Price.L g / 2) :
    let μ := TargetUpper.observed P Q X ((a / initial g y) • Y) (target g y)
    klDiv μ (μ.fst.prod μ.snd) ≠ ∞ ∧
      (klDiv μ (μ.fst.prod μ.snd)).toReal = sharedAt P Q X Y a g y :=
  TargetUpper.exact_kl P Q X ((a / initial g y) • Y) (TwoObservations.range hg hy hy').1


section Average

open Finset

variable {L : Type} [Fintype L] (w : Law L)

private theorem average_F (P : L → Profile n) (t : ℝ) :
    F (Labels.profile w P) t = ∑ l, w.prob l * F (P l) t := by
  simp only [F, Labels.profile, mul_sum]
  exact sum_congr rfl fun i _ => by ring

/-- Average the integral term without interchanging an improper derivative
with the label integral. Its value is fixed by the endpoint informations. -/
theorem average_integral (P Q : L → Profile n) (b : ℝ) (hn : 0 < (n : ℝ)) :
    (∫ s in (0 : ℝ)..b, TwoObservations.q (Labels.profile w P) (Labels.profile w Q) s) =
      ∑ l, w.prob l * ∫ s in (0 : ℝ)..b, TwoObservations.q (P l) (Q l) s := by
  have he (p₁ p₂ : Profile n) :
      (∫ s in (0 : ℝ)..b, TwoObservations.q p₁ p₂ s) =
        F p₁ (-b) - F p₁ 0 + (F p₂ (-b) - F p₂ 0) + b := by
    linarith only [(integral_identity hn p₁ p₂ b).2]
  simp only [he, average_F, mul_add, mul_sub, sum_add_distrib, sum_sub_distrib,
    ← sum_mul, w.total, one_mul]

variable {I J : Type} [Fintype I] [Fintype J] [MeasurableSpace I] [MeasurableSpace J]
    [MeasurableSingletonClass I] [MeasurableSingletonClass J]
    (P : L → Law I) (Q : L → Law J) (A : L → I → V n) (B : L → J → V n)

/-- Take `L` to enumerate the pairs of labels. The finite inputs may
depend on the pair, with the two words independent at each pair.
In the channel, each input law only depends on its own label. -/
theorem comparison_labels {a b g y : ℝ} (ha : a ^ 2 = g) (hb : b ^ 2 = g)
    (hg : 1 / 4 ≤ g) (hy : 0 ≤ y) (hy' : y ≤ Price.L g / 2) (hn : 0 < (n : ℝ)) :
    2 / (n : ℝ) * ((∑ l, w.prob l * sharedAt (P l) (Q l) (A l) (B l) a g y) +
      (∑ l, w.prob l * sharedAt (Q l) (P l) (B l) (A l) b g y)) ≤
      Price.L g - (∑ l, w.prob l * gain (P l) (Q l) (A l) (B l) a b) -
        (∑ l, w.prob l * gain (Q l) (P l) (B l) (A l) b a) +
        ∫ s in (0 : ℝ)..(2*y), TwoObservations.q
          (Labels.profile w (fun l => privateProfile (P l) (A l) g hn))
          (Labels.profile w (fun l => privateProfile (Q l) (B l) g hn)) s := by
  have he := sum_le_sum (s := univ) (fun l _ =>
    mul_le_mul_of_nonneg_left (comparison_at (P l) (Q l) (A l) (B l) ha hb hg hy hy' hn)
      (w.nonneg l))
  rw [average_integral _ _ _ _ hn]
  simp only [mul_add, mul_sub, sum_sub_distrib, sum_add_distrib, ← sum_mul, w.total, one_mul,
    mul_left_comm _ (2 / (n : ℝ)), ← mul_sum] at he
  rw [mul_add]
  exact he

end Average


end Letters.PrivateComparison
