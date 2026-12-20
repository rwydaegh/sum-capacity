import Letters.ConditionalShift
import Letters.InformationDerivative
import Letters.Channel

/-! A finite user draws a label and then an input letter. The label
also tells the receiver which mixture to use when estimating the noise.
Here t denotes noise variance, not standard deviation. -/
noncomputable section

namespace Letters

open MeasureTheory ProbabilityTheory Entropy Channel
open scoped ENNReal RealInnerProductSpace

def Entropy.Law.dist {ι : Type} [Fintype ι] [MeasurableSpace ι] (p : Law ι) : Measure ι :=
  Measure.sum (fun i => ENNReal.ofReal (p.prob i) • Measure.dirac i)

instance Entropy.Law.dist_probability {ι : Type} [Fintype ι] [MeasurableSpace ι] (p : Law ι) :
    IsProbabilityMeasure p.dist where
  measure_univ := by
    simp only [Law.dist, Measure.sum_apply _ MeasurableSet.univ, smul_apply,
      measure_univ, smul_eq_mul, mul_one, tsum_fintype]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => p.nonneg i), p.total, ENNReal.ofReal_one]

theorem Entropy.Law.integral_dist {ι E : Type} [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (p : Law ι) (f : ι → E) :
    (∫ i, f i ∂p.dist) = ∑ i, p.prob i • f i := by
  have hi : Integrable f p.dist := Integrable.of_finite
  rw [Law.dist,integral_sum_measure hi,tsum_fintype]
  simp [integral_smul_measure, ENNReal.toReal_ofReal (p.nonneg _)]

structure Sender (n : ℕ) where
  W : Type
  I : Type
  [labels : Fintype W]
  [letters : Fintype I]
  [mW : MeasurableSpace W]
  [mI : MeasurableSpace I]
  [sW : MeasurableSingletonClass W]
  [sI : MeasurableSingletonClass I]
  r : Law W
  q : W → Law I
  X : I → Space n

attribute [instance] Sender.labels Sender.letters Sender.mW Sender.mI Sender.sW Sender.sI

namespace Sender

variable {n : ℕ} (u : Sender n)

def joint : Law (u.W × u.I) where
  prob i := u.r.prob i.1 * (u.q i.1).prob i.2
  nonneg i := mul_nonneg (u.r.nonneg _) ((u.q _).nonneg _)
  total := by simp [Fintype.sum_prod_type, ← Finset.mul_sum, Law.total]

def mul (c : ℝ) : Sender n := { u with X := c • u.X }

def law := u.joint.dist.prod (stdGaussian (Space n))

instance law_probability : IsProbabilityMeasure u.law := by unfold law; infer_instance

def obs (t : ℝ) (i : u.W × u.I) (z : Space n) : u.W × Space n :=
  (i.1, u.X i.2 + Real.sqrt t • z)

def score (t : ℝ) (y : u.W × Space n) :=
  (Real.sqrt t)⁻¹ • ShiftLaw.score (u.q y.1) (ShiftLaw.units (Real.sqrt t) u.X)
    ((Real.sqrt t)⁻¹ • y.2)

def f (t : ℝ) (i : u.W × u.I) (z : Space n) := u.score t (u.obs t i z)

def projected (t : ℝ) (v : Space n) :=
  ∫ w, ⟪v, u.f t w.1 w.2⟫ ^ 2 ∂u.law

def conditional (t : ℝ) (z : Space n) := ∫ i, u.f t i z ∂u.joint.dist

def info (s : ℝ) := ∑ w, u.r.prob w * InformationDerivative.information (u.q w) u.X s

end Sender

end Letters
