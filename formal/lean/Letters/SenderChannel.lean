import Letters.SenderGain
import Letters.PrivateLabels
import Letters.ChannelResidual

/-! A finite channel input as a sender. The alphabets consist of the values
actually taken by the input and label, and may contain zero-probability
letters. The underlying sampling spaces need not be finite. -/

noncomputable section

namespace Letters

open MeasureTheory ProbabilityTheory

variable {n : ℕ}

namespace Sender

variable (u v : Sender n)

/-- Law of the signal when its common label is unavailable. -/
def marginal : Entropy.Law u.I where
  prob i := ∑ w, u.r.prob w * (u.q w).prob i
  nonneg i := Finset.sum_nonneg fun w _ => mul_nonneg (u.r.nonneg w) ((u.q w).nonneg i)
  total := by
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, Entropy.Law.total, mul_one]

/-- Ordinary entropy in nats, with the sender's own label given. -/
def residual (a : ℝ) : ℝ :=
  ∑ w, u.r.prob w * Entropy.entropy (u.q w) (a • u.X)

def selected (s : Bool) (w : u.W) : Entropy.Law u.I :=
  if s then u.q w else u.marginal

/-- Select which labels are given before averaging the output entropy. -/
def output (a : ℝ) (s t : Bool) : ℝ :=
  ∑ w, u.r.prob w * ∑ l, v.r.prob l *
    Entropy.entropy (ShiftLaw.mix (u.selected s w) (v.selected t l))
      (fun ij => u.X ij.1 + a • v.X ij.2)

/-- Output entropy given just the desired user's label. -/
def common (a : ℝ) : ℝ :=
  ∑ w, u.r.prob w * Entropy.entropy (ShiftLaw.mix (u.q w) v.marginal)
    (fun ij => u.X ij.1 + a • v.X ij.2)

/-- The term Dᵢ in the common-message estimate. Its subtracted entropy
concerns the desired sender as observed at the opposite receiver. -/
def commonTerm (a b : ℝ) : ℝ :=
  2 / (n : ℝ) * (u.common v a - u.residual b)

theorem output_common (a : ℝ) : u.output v a true false = u.common v a := by
  simp only [output, selected, Bool.false_eq_true, ite_true, ite_false, ← Finset.sum_mul,
    v.r.total, one_mul, common]

private theorem zero_entropy {ι : Type} [Fintype ι] (p : Entropy.Law ι) :
    Entropy.entropy p (0 : ι → Channel.Space n) = OutputDivergence.noise n := by
  let μ := stdGaussian (Channel.Space n)
  have he := Smoothed.finite_entropy (μ := μ) (measurable_const (a := ()))
    (0 : Unit → Channel.Space n)
  exact (PrivateComparison.entropy_zero p (Smoothed.law μ (fun _ => ()))).trans he.symm

/-- Conditional information at a fixed precision in ordinary nats. -/
theorem info_eq_residual (s : ℝ) :
    u.info s = u.residual (Real.sqrt s) - OutputDivergence.noise n := by
  simp only [info, InformationDerivative.information, residual, zero_entropy,
    mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, u.r.total, one_mul]

theorem gain_eq (a b : ℝ) :
    u.gain v a b = 2 / (n : ℝ) * (u.output v a true true - v.residual a) -
      2 / (n : ℝ) * (u.residual b - OutputDivergence.noise n) := by
  simp only [gain, PrivateComparison.gain, zero_entropy, output, selected, ite_true,
    residual, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, v.r.total, u.r.total, one_mul]
  simp only [mul_left_comm (u.r.prob _) (2 / (n : ℝ)),
    mul_left_comm (v.r.prob _) (2 / (n : ℝ)), ← Finset.mul_sum]

end Sender

namespace Channel

open Smoothed PrivateLabels

/-- Retain all values, even on null events. The regular conditional law
provides a probability vector also at zero-mass labels. -/
def Input.sender (x : Input n) (hx : (Set.range x.X).Finite) (hw : (Set.range x.label).Finite) :
    Sender n :=
  letI := hx.fintype
  letI := hw.fintype
  let A := Set.rangeFactorization x.X
  have : Nonempty (Set.range x.X) := Nonempty.map A (nonempty_of_isProbabilityMeasure x.μ)
  { W := Set.range x.label
    I := Set.range x.X
    r := law x.μ (Set.rangeFactorization x.label)
    q := fun w => law (condDistrib A x.label x.μ w.val) id
    X := fun i => i.val }

theorem sender_weights (x : Input n) (hx : (Set.range x.X).Finite)
    (hw : (Set.range x.label).Finite) (ω : x.Ω) :
    let _ := hx.fintype
    (x.sender hx hw).q (Set.rangeFactorization x.label ω) =
      weights x.μ x.label (Set.rangeFactorization x.X) ω := rfl

section Finite

variable {Ω Γ ι κ W : Type} [MeasurableSpace Ω] [MeasurableSpace Γ] [MeasurableSpace W]
    [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [Fintype κ] [MeasurableSpace κ] [MeasurableSingletonClass κ]
    {μ : Measure Ω} {ν : Measure Γ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {A : Ω → ι} {B : Γ → κ} {L : Ω → W}

omit [MeasurableSpace ι] [MeasurableSingletonClass ι] in
private theorem law_ext {p q : Entropy.Law ι} (h : ∀ i, p.prob i = q.prob i) : p = q := by
  cases p
  cases q
  simp only [Entropy.Law.mk.injEq]
  exact funext h

private theorem expectation (hA : Measurable A) (f : ι → ℝ) :
    (∑ i, (law μ A).prob i * f i) = ∫ ω, f (A ω) ∂μ := by
  have hi : Integrable f (μ.map A) := Integrable.of_finite
  rw [← integral_map hA.aemeasurable hi.aestronglyMeasurable, integral_fintype hi]
  rfl

private theorem pair_expectation (hA : Measurable A) (hB : Measurable B) (f : ι → κ → ℝ) :
    (∑ i, (law μ A).prob i * ∑ j, (law ν B).prob j * f i j) =
      ∫ ω, f (A ω.1) (B ω.2) ∂μ.prod ν := by
  have hi : Integrable (Function.uncurry f) ((μ.map A).prod (ν.map B)) := Integrable.of_finite
  rw [Measure.map_prod_map μ ν hA hB] at hi
  have ht := hi.comp_measurable (hA.prodMap hB)
  rw [integral_prod _ (show Integrable (fun ω => f (A ω.1) (B ω.2)) (μ.prod ν) from ht)]
  simp_rw [expectation hB, expectation hA]

private theorem mean_weights (hL : Measurable L) (hA : Measurable A) (i : ι) :
    (∫ ω, (weights μ L A ω).prob i ∂μ) = (law μ A).prob i := by
  have : Nonempty ι := Nonempty.map A (nonempty_of_isProbabilityMeasure μ)
  simp only [weights, law, Measure.map_id]
  rw [integral_congr_ae (condDistrib_ae_eq_condExp hL hA (measurableSet_singleton i)),
    integral_condExp_indicator hL (hA (measurableSet_singleton i)), measureReal_def,
    measureReal_def, Measure.map_apply hA (measurableSet_singleton i)]

private theorem mean_conditional (hL : Measurable L) (hA : Measurable A) (z : ι → Space n) :
    (∫ ω, Entropy.entropy (weights μ L A ω) z ∂μ) = entropyGiven μ L (z ∘ A) := by
  have : Nonempty ι := Nonempty.map A (nonempty_of_isProbabilityMeasure μ)
  have hz := measurable_of_finite z
  rw [entropyGiven_comp hL hA hz, conditional,
    integral_map hL.aemeasurable (measurable_entropy (condDistrib A L μ) hz).aestronglyMeasurable]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  exact (finite_entropy (μ := condDistrib A L μ (L ω)) measurable_id z).symm

private theorem constant_weights (hA : Measurable A) (w : W) (ω : Ω) :
    weights μ (fun _ => w) A ω = law μ A := by
  have : Nonempty ι := Nonempty.map A (nonempty_of_isProbabilityMeasure μ)
  have hm : IsProbabilityMeasure (μ.map A) :=
    (Measure.isProbabilityMeasure_map_iff hA.aemeasurable).mpr inferInstance
  have he : condDistrib A (fun _ => w) μ =ᵐ[μ.map (fun _ => w)] Kernel.const W (μ.map A) := by
    refine condDistrib_ae_eq_of_measure_eq_compProd_of_measurable measurable_const hA ?_
    rw [Measure.compProd_const]
    exact (indepFun_const_left w A).map_prod_eq_prod_map_map
      measurable_const.aemeasurable hA.aemeasurable
  have hw : condDistrib A (fun _ => w) μ w = μ.map A := by
    obtain ⟨_, hw⟩ := (ae_of_ae_map (measurable_const (a := w)).aemeasurable he).exists
    exact hw
  apply law_ext
  intro i
  simp only [weights, law, Measure.map_id, hw]

end Finite

theorem sender_marginal (x : Input n) (hx : (Set.range x.X).Finite)
    (hw : (Set.range x.label).Finite) :
    let _ := hx.fintype
    (x.sender hx hw).marginal = law x.μ (Set.rangeFactorization x.X) := by
  let _ := hx.fintype
  let _ := hw.fintype
  apply law_ext
  intro i
  refine (expectation (μ := x.μ) x.measurable_label.rangeFactorization
    (fun w => ((x.sender hx hw).q w).prob i)).trans ?_
  exact mean_weights x.measurable_label x.measurable_X.rangeFactorization i

theorem sender_entropy (a : ℝ) (x : Input n) (hx : (Set.range x.X).Finite)
    (hw : (Set.range x.label).Finite) :
    (x.sender hx hw).residual a = entropyGiven x.μ x.label (fun ω => a • x.X ω) := by
  let _ := hx.fintype
  let _ := hw.fintype
  refine (expectation (μ := x.μ) x.measurable_label.rangeFactorization
    (fun w => Entropy.entropy ((x.sender hx hw).q w) (a • (x.sender hx hw).X))).trans ?_
  exact mean_conditional x.measurable_label x.measurable_X.rangeFactorization
    (fun i => a • i.val)

theorem sender_residual (a : ℝ) (x y : Input n) (hy : (Set.range y.X).Finite)
    (hv : (Set.range y.label).Finite) :
    (y.sender hy hv).residual a = residual a x y :=
  (sender_entropy a y hy hv).trans (residual_eq a x y).symm

theorem sender_info (s : ℝ) (x : Input n) (hx : (Set.range x.X).Finite)
    (hw : (Set.range x.label).Finite) :
    (x.sender hx hw).info s =
      entropyGiven x.μ x.label (fun ω => Real.sqrt s • x.X ω) - OutputDivergence.noise n := by
  rw [Sender.info_eq_residual, sender_entropy]

private def baseLabel (x : Input n) : x.W :=
  x.label (Classical.choice (nonempty_of_isProbabilityMeasure x.μ))

private def given (x : Input n) (s : Bool) : Input n :=
  { x with
    label := if s then x.label else fun _ => baseLabel x
    measurable_label := by split; exacts [x.measurable_label, measurable_const] }

private theorem sender_selected (x : Input n) (hx : (Set.range x.X).Finite)
    (hw : (Set.range x.label).Finite) (s : Bool) (ω : x.Ω) :
    let _ := hx.fintype
    (x.sender hx hw).selected s (Set.rangeFactorization x.label ω) =
      weights x.μ (given x s).label (Set.rangeFactorization x.X) ω := by
  let _ := hx.fintype
  cases s
  · exact (sender_marginal x hx hw).trans
      (constant_weights x.measurable_X.rangeFactorization (baseLabel x) ω).symm
  · rfl

section Outputs

open Quantize

variable {ι κ : Type} [Fintype ι] [Fintype κ]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [MeasurableSpace κ] [MeasurableSingletonClass κ]

private theorem given_output (x y : Input n) (s t : Bool)
    {A : x.Ω → ι} {B : y.Ω → κ} (hA : Measurable A) (hB : Measurable B) (z : ι × κ → Space n) :
    (∫ ω, Entropy.entropy (ShiftLaw.mix (weights x.μ (given x s).label A ω.1)
      (weights y.μ (given y t).label B ω.2)) z ∂x.μ.prod y.μ) =
      entropyGiven (x.μ.prod y.μ) (fun ω => ((given x s).label ω.1, (given y t).label ω.2))
        (fun ω => z (A ω.1, B ω.2)) := by
  classical
  have hL : Measurable (fun ω : x.Ω × y.Ω =>
      ((given x s).label ω.1, (given y t).label ω.2)) :=
    ((given x s).measurable_label.comp measurable_fst).prodMk
      ((given y t).measurable_label.comp measurable_snd)
  have hC : Measurable (fun ω : x.Ω × y.Ω => (A ω.1, B ω.2)) :=
    (hA.comp measurable_fst).prodMk (hB.comp measurable_snd)
  refine Eq.trans ?_ (entropyGiven_finite hL hC z).symm
  refine integral_congr_ae ?_
  filter_upwards [weights_joint (given x s) (given y t) (A := A) (B := B) hA hB] with ω hw
  exact ((congrArg (FiniteLabels.entropy z) hw).trans (FiniteLabels.entropy_eq z _)).symm

private theorem omit_constant {Ω W V : Type} [MeasurableSpace Ω] [mW : MeasurableSpace W]
    [mV : MeasurableSpace V] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {A : Ω → ι} (hA : Measurable A) {L : Ω → W} {R : Ω → V}
    (hL : Measurable L) (hR : Measurable R)
    (he : mW.comap L = mV.comap R) (z : ι → Space n) :
    entropyGiven μ L (z ∘ A) = entropyGiven μ R (z ∘ A) := by
  classical
  rw [entropyGiven_finite hL hA, entropyGiven_finite hR hA, he]

private theorem output_pair (a : ℝ) (x y : Input n) (s t : Bool)
    {A : x.Ω → ι} {B : y.Ω → κ} (hA : Measurable A) (hB : Measurable B)
    (X : ι → Space n) (Y : κ → Space n) (hx : x.X = X ∘ A) (hy : y.X = Y ∘ B) :
    (∫ ω, Entropy.entropy (ShiftLaw.mix (weights x.μ (given x s).label A ω.1)
      (weights y.μ (given y t).label B ω.2)) (fun ij => X ij.1 + a • Y ij.2)
        ∂x.μ.prod y.μ) = output a x y s t := by
  let z := fun ij : ι × κ => X ij.1 + a • Y ij.2
  have hL : Measurable (fun ω : x.Ω × y.Ω => x.label ω.1) :=
    x.measurable_label.comp measurable_fst
  have hR : Measurable (fun ω : x.Ω × y.Ω => y.label ω.2) :=
    y.measurable_label.comp measurable_snd
  have hC : Measurable (fun ω : x.Ω × y.Ω => (A ω.1, B ω.2)) :=
    (hA.comp measurable_fst).prodMk (hB.comp measurable_snd)
  refine (given_output x y s t hA hB z).trans ?_
  cases s <;> cases t <;> simp only [given, output, hx, hy, Bool.false_eq_true, ite_false, ite_true]
  · exact omit_constant hC measurable_const measurable_const
      (by rw [MeasurableSpace.comap_const, MeasurableSpace.comap_const]) z
  · refine omit_constant hC (measurable_const.prodMk hR) hR ?_ z
    exact (MeasurableSpace.comap_prodMk (mβ := x.labelSpace) (mγ := y.labelSpace)
      (fun _ : x.Ω × y.Ω => baseLabel x) (fun ω => y.label ω.2)).trans
        (by rw [MeasurableSpace.comap_const, bot_sup_eq])
  · refine omit_constant hC (hL.prodMk measurable_const) hL ?_ z
    exact (MeasurableSpace.comap_prodMk (mβ := x.labelSpace) (mγ := y.labelSpace)
      (fun ω : x.Ω × y.Ω => x.label ω.1) (fun _ => baseLabel y)).trans
        (by rw [MeasurableSpace.comap_const, sup_bot_eq])
  · rfl

end Outputs

/-- All four choices of known labels, with the original signed gain. -/
theorem sender_output (s t : Bool) (a : ℝ) (x y : Input n)
    (hx : (Set.range x.X).Finite) (hy : (Set.range y.X).Finite)
    (hw : (Set.range x.label).Finite) (hv : (Set.range y.label).Finite) :
    (x.sender hx hw).output (y.sender hy hv) a s t = output a x y s t := by
  let _ := hx.fintype
  let _ := hy.fintype
  let _ := hw.fintype
  let _ := hv.fintype
  let u := x.sender hx hw
  let v := y.sender hy hv
  let z := fun ij : Set.range x.X × Set.range y.X => ij.1.val + a • ij.2.val
  refine (pair_expectation (μ := x.μ) (ν := y.μ) x.measurable_label.rangeFactorization
    y.measurable_label.rangeFactorization (fun w l =>
      Entropy.entropy (ShiftLaw.mix (u.selected s w) (v.selected t l)) z)).trans ?_
  refine Eq.trans ?_ (output_pair a x y s t x.measurable_X.rangeFactorization
    y.measurable_X.rangeFactorization (fun i => i.val) (fun j => j.val) rfl rfl)
  exact integral_congr_ae (ae_of_all _ fun ω => congrArg (fun p => Entropy.entropy p z)
    (congrArg₂ ShiftLaw.mix (sender_selected x hx hw s ω.1) (sender_selected y hy hv t ω.2)))

/-- Averaging each fixed-label advantage gives the private increment
defined directly on channel inputs. -/
theorem sender_gain (a b : ℝ) (x y : Input n)
    (hx : (Set.range x.X).Finite) (hy : (Set.range y.X).Finite)
    (hw : (Set.range x.label).Finite) (hv : (Set.range y.label).Finite) :
    (x.sender hx hw).gain (y.sender hy hv) a b = OutputDivergence.privateGain a b x y := by
  rw [Sender.gain_eq, sender_output, sender_residual a x y, sender_residual b y x]
  rfl

theorem sender_gap (g a b : ℝ) (x y : Input n)
    (hx : (Set.range x.X).Finite) (hy : (Set.range y.X).Finite)
    (hw : (Set.range x.label).Finite) (hv : (Set.range y.label).Finite) :
    Price.L g - (x.sender hx hw).gain (y.sender hy hv) a b -
      (y.sender hy hv).gain (x.sender hx hw) b a = OutputDivergence.gap g a b x y := by
  rw [sender_gain, sender_gain]
  rfl

theorem sender_common (a : ℝ) (x y : Input n)
    (hx : (Set.range x.X).Finite) (hy : (Set.range y.X).Finite)
    (hw : (Set.range x.label).Finite) (hv : (Set.range y.label).Finite) :
    (x.sender hx hw).common (y.sender hy hv) a = output a x y true false := by
  rw [← Sender.output_common, sender_output]

theorem sender_c (a : ℝ) (x y : Input n)
    (hx : (Set.range x.X).Finite) (hy : (Set.range y.X).Finite)
    (hw : (Set.range x.label).Finite) (hv : (Set.range y.label).Finite) :
    row a x y true false = 2 / (n : ℝ) * ((x.sender hx hw).common (y.sender hy hv) a -
      (y.sender hy hv).residual a) := by
  rw [sender_common, sender_residual a x y]
  rfl

/-- The order of the subtracted terms is exchanged between c₁+c₂ and
D₁+D₂. Their sum recovers the third constraint exactly. -/
theorem sender_D (a b : ℝ) (x y : Input n)
    (hx : (Set.range x.X).Finite) (hy : (Set.range y.X).Finite)
    (hw : (Set.range x.label).Finite) (hv : (Set.range y.label).Finite) :
    (x.sender hx hw).commonTerm (y.sender hy hv) a b +
      (y.sender hy hv).commonTerm (x.sender hx hw) b a = (rows a b x y).D := by
  simp only [Sender.commonTerm, sender_common, sender_residual a x y, sender_residual b y x,
    Rows.D, rows, row]
  ring

private theorem dist_law {Ω ι : Type} [MeasurableSpace Ω] [Fintype ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (A : Ω → ι) :
    (law μ A).dist = μ.map A := by
  simp only [Entropy.Law.dist, law, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _),
    Measure.sum_smul_dirac]

theorem sender_marginal_dist (x : Input n) (hx : (Set.range x.X).Finite)
    (hw : (Set.range x.label).Finite) :
    (x.sender hx hw).marginal.dist = x.μ.map (Set.rangeFactorization x.X) := by
  let _ := hx.fintype
  rw [sender_marginal]
  exact dist_law _ _

theorem sender_signal_law (x : Input n) (hx : (Set.range x.X).Finite)
    (hw : (Set.range x.label).Finite) :
    (x.sender hx hw).marginal.dist.map (x.sender hx hw).X = x.μ.map x.X := by
  have hm : Measurable (x.sender hx hw).X := measurable_of_finite _
  rw [sender_marginal_dist]
  exact Measure.map_map hm x.measurable_X.rangeFactorization

theorem sender_expectation (x : Input n) (hx : (Set.range x.X).Finite)
    (hw : (Set.range x.label).Finite) {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (f : Space n → E) :
    let u := x.sender hx hw
    (∑ i, u.marginal.prob i • f (u.X i)) = ∫ ω, f (x.X ω) ∂x.μ := by
  let u := x.sender hx hw
  change (∑ i, u.marginal.prob i • f (u.X i)) = _
  rw [← Entropy.Law.integral_dist u.marginal (fun i => f (u.X i))]
  have hi : Integrable (fun i => f (u.X i)) u.marginal.dist := Integrable.of_finite
  rw [sender_marginal_dist] at hi ⊢
  exact integral_map x.measurable_X.rangeFactorization.aemeasurable hi.aestronglyMeasurable

theorem sender_power (x : Input n) (hx : (Set.range x.X).Finite)
    (hw : (Set.range x.label).Finite) :
    let u := x.sender hx hw
    (∑ i, u.marginal.prob i * ‖u.X i‖ ^ 2) / (n : ℝ) = x.power :=
  congrArg (· / (n : ℝ)) (sender_expectation x hx hw (fun z => ‖z‖ ^ 2))

private theorem weighted_probability {Ω ι W : Type} [MeasurableSpace Ω] [MeasurableSpace W]
    [MeasurableSingletonClass W] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [StandardBorelSpace ι] [Nonempty ι] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {A : Ω → ι} {L : Ω → W} (hL : Measurable L) (hA : Measurable A) (w : W) (i : ι) :
    μ.real (L ⁻¹' {w}) * (condDistrib A L μ w).real {i} =
      μ.real (A ⁻¹' {i} ∩ L ⁻¹' {w}) := by
  have hs := hL (measurableSet_singleton w)
  have ht := hA (measurableSet_singleton i)
  calc
    _ = ∫ _ in L ⁻¹' {w}, (condDistrib A L μ w).real {i} ∂μ := by
      rw [setIntegral_const, smul_eq_mul]
    _ = ∫ ω in L ⁻¹' {w}, (condDistrib A L μ (L ω)).real {i} ∂μ := by
      refine setIntegral_congr_fun hs fun ω hω => ?_
      rw [show L ω = w from hω]
    _ = _ := by
      rw [integral_congr_ae (ae_restrict_of_ae
        (condDistrib_ae_eq_condExp (μ := μ) hL hA (measurableSet_singleton i))),
        setIntegral_condExp hL.comap_le ((integrable_const _).indicator ht)
          (show MeasurableSet[MeasurableSpace.comap L inferInstance] (L ⁻¹' {w}) from
            ⟨{w}, measurableSet_singleton w, rfl⟩),
        integral_indicator_const _ ht, measureReal_restrict_apply ht, smul_eq_mul, mul_one]

/-- Every label and signal pair has the same mass as under the original
sampling law. This includes labels of probability zero. -/
theorem sender_joint (x : Input n) (hx : (Set.range x.X).Finite)
    (hw : (Set.range x.label).Finite) :
    let _ := hx.fintype
    let _ := hw.fintype
    (x.sender hx hw).joint = law x.μ (fun ω =>
      (Set.rangeFactorization x.label ω, Set.rangeFactorization x.X ω)) := by
  let _ := hx.fintype
  let _ := hw.fintype
  let A := Set.rangeFactorization x.X
  let L := Set.rangeFactorization x.label
  have : Nonempty (Set.range x.X) := Nonempty.map A (nonempty_of_isProbabilityMeasure x.μ)
  have hL : Measurable L := x.measurable_label.rangeFactorization
  have hA : Measurable A := x.measurable_X.rangeFactorization
  apply law_ext
  rintro ⟨w, i⟩
  change Set.range x.label at w
  change Set.range x.X at i
  change (x.μ.map L).real {w} * ((condDistrib A x.label x.μ w.val).map id).real {i} =
    (x.μ.map (fun ω => (L ω, A ω))).real {(w, i)}
  rw [Measure.map_id, map_measureReal_apply hL (measurableSet_singleton _),
    map_measureReal_apply (hL.prodMk hA) (measurableSet_singleton _)]
  have he : L ⁻¹' {w} = x.label ⁻¹' {w.val} := by
    ext ω
    exact Subtype.ext_iff
  rw [he, weighted_probability x.measurable_label hA]
  congr 1
  ext ω
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Prod.mk.injEq]
  exact ⟨fun h => ⟨Subtype.ext h.2, h.1⟩, fun h => ⟨h.2, congrArg Subtype.val h.1⟩⟩

theorem sender_joint_dist (x : Input n) (hx : (Set.range x.X).Finite)
    (hw : (Set.range x.label).Finite) :
    (x.sender hx hw).joint.dist = x.μ.map (fun ω =>
      (Set.rangeFactorization x.label ω, Set.rangeFactorization x.X ω)) := by
  let _ := hx.fintype
  let _ := hw.fintype
  rw [sender_joint]
  exact dist_law _ _

end Channel
end Letters
