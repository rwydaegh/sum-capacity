import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import Letters.Ensemble
import Letters.Projection
import Letters.Radial
import Letters.MarkLaw
import Letters.Detection

/-! The decoder of Proposition 3 at a fixed transmitted index. All the
probabilities are under a single product law. In particular we do not
condition the Gaussian noise on the outcome of a mark. -/
noncomputable section

namespace Letters.Receiver
open MeasureTheory ProbabilityTheory Real Ensemble Projection Detection
open scoped NNReal InnerProductSpace

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def entry (i : ι) : Slot ι := some (some i)
def privateSlot : Slot ι := some none
def noiseSlot : Slot ι := none

def D (e : E) (i : ι) (ω : Sample ι E) := direction e (X (entry i) ω)
def Z (e : E) (i : ι) (ω : Sample ι E) := ⟪D e i ω, X privateSlot ω⟫_ℝ
def offset (s a : ℝ) (j : ι) (ω : Sample ι E) :=
  s • X (entry j) ω + a • X noiseSlot ω
def W (e : E) (s a : ℝ) (j i : ι) (ω : Sample ι E) := ⟪D e i ω, offset s a j ω⟫_ℝ
def marked (e : E) (x b : ℝ) (i : ι) (ω : Sample ι E) := U i ω < Marks.mark x b (Z e i ω)

def error (e : E) (x b s a : ℝ) (j : ι) : Set (Sample ι E) :=
  {ω | ¬ Marks.success j (marked e x b) (Z e) (W e s a j) b ω}

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {e : E}

theorem measurable_D (e : E) (i : ι) : Measurable (D e i) :=
  (measurable_direction e).comp (measurable_X (entry i))

theorem measurable_Z (e : E) (i : ι) : Measurable (Z e i) :=
  (measurable_D e i).inner (measurable_X privateSlot)

variable [Fintype ι]

theorem private_law (he : ‖e‖ = 1) (i : ι) :
    HasLaw (Z e i) (gaussianReal 0 1) (law ι E) := by
  refine projected (measurable_D e i) (fun _ => norm_direction he _) (X_law privateSlot) ?_
  exact ((independent (ι := ι) (E := E)).indepFun
    (show entry i ≠ privateSlot by simp [entry, privateSlot])).comp
      (measurable_direction e) measurable_id

theorem bit_independent (e : E) (i : ι) : IndepFun (Z e i) (U i) (law ι E) :=
  independent_draw (f := fun y => ⟪direction e (y (entry i)), y privateSlot⟫_ℝ)
    (((measurable_direction e).comp (measurable_pi_apply (entry i))).inner
      (measurable_pi_apply privateSlot)) i

def variance (s a : ℝ) : ℝ≥0 := (s^2).toNNReal + (a^2).toNNReal

theorem variance_eq (s a : ℝ) : (variance s a : ℝ) = s^2 + a^2 := by
  simp [variance, sq_nonneg]

theorem projected_pair (he : ‖e‖ = 1) (i : ι) (l : Slot ι) (hl : l ≠ entry i)
    (hn : l ≠ noiseSlot) (s a : ℝ) :
    HasLaw (fun ω => ⟪D e i ω, s • X l ω + a • X noiseSlot ω⟫_ℝ)
      (gaussianReal 0 (variance s a)) (law ι E) := by
  have hi := independent (ι := ι) (E := E)
  refine projected_sum (measurable_D e i) (fun _ => norm_direction he _)
    (X_law l) (X_law noiseSlot) (hi.indepFun hn) ?_ s a
  exact (hi.indepFun_prodMk measurable_X l noiseSlot (entry i) hl
    (by simp [entry, noiseSlot])).symm.comp (measurable_direction e) measurable_id

/-- Here a is the standard deviation of the rescaled channel noise.
The receiver sees Z + s vⱼ + a G. Its test uses only this vector, the
public list and the bit on each entry. -/
theorem error_le (he : ‖e‖ = 1) (j : ι) {x β s a : ℝ}
    (h : Large β x (Module.finrank ℝ E))
    (hM : (Fintype.card ι : ℝ) = exp x)
    (hs : s = amplitude β x (Module.finrank ℝ E))
    (ha : a^2 ≤ s^2) (ha' : a^2 ≤ 1) :
    (law ι E).real (error e x (threshold β x) s a j) ≤ 5 / x^2 := by
  let b := threshold β x
  have hp : 0 < s := hs.symm ▸ (signal h).1
  have hv : 0 < (variance s a : ℝ) := by rw [variance_eq]; positivity
  have hw : 0 < (variance 1 a : ℝ) := by rw [variance_eq]; positivity
  have hm (i : ι) := Marks.mark_law x b (private_law he i) (U_law i) (bit_independent e i)
  have hg (i : ι) (hij : i ≠ j) : HasLaw (W e s a j i) (gaussianReal 0 (variance s a))
      (law ι E) :=
    projected_pair he i (entry j) (by simp [entry, Ne.symm hij]) (by simp [entry, noiseSlot]) s a
  let strength := fun ω : Sample ι E => s * ‖X (entry j) ω‖
  let noise := fun ω : Sample ι E =>
    ⟪D e j ω, (1:ℝ) • X privateSlot ω + a • X noiseSlot ω⟫_ℝ
  have hn : HasLaw noise (gaussianReal 0 (variance 1 a)) (law ι E) :=
    projected_pair he j privateSlot (by simp [privateSlot, entry])
      (by simp [privateSlot, noiseSlot]) 1 a
  have heq (ω : Sample ι E) : Z e j ω + W e s a j j ω = strength ω + noise ω := by
    simp only [Z, W, strength, noise, D, offset, inner_add_right, real_inner_smul_right,
      one_mul, direction_inner]
    ring
  have hrad : (law ι E).real {ω | strength ω < b+2+3*√(log x)} ≤ 2*s^2 := by
    have hh : b+2+3*√(log x) ≤ s * √(Module.finrank ℝ E) - 1 := by rw [hs]; exact (signal h).2
    have hm' : MeasurableSet {v : E | s * ‖v‖ < s * √(Module.finrank ℝ E) - 1} :=
      measurableSet_lt (measurable_const.mul measurable_norm) measurable_const
    refine (measureReal_mono (μ := law ι E) (s₂ := {ω | strength ω < s * √(Module.finrank ℝ E) - 1})
      (fun ω hw' => lt_of_lt_of_le hw' hh)).trans ?_
    exact ((X_law (E := E) (entry j)).measureReal_eq
      (p := fun v => s * ‖v‖ < s * √(Module.finrank ℝ E) - 1) hm').trans_le (Radial.short_bound hp)
  obtain ⟨hb,hx,_⟩ := threshold_bounds h
  have hu := Marks.error_bound j (marked e x b) (Z e) (W e s a j) hv hw hb hx
    (fun i => (hm i).2) (hm j).1 hg strength noise heq hn (by positivity) hrad
  rw [hM] at hu
  refine hu.trans ?_
  have htail := tail_sum h hv hw (by rw [variance_eq, ← hs]; linarith)
    (by rw [variance_eq]; linarith)
  rw [← hs] at htail
  exact htail

end Letters.Receiver
