import Six.EntranceRealDrop
import Six.EntranceRealLabels

/-! Block scores and divergence on the same pair of posterior tables.
The coarse probabilities are used for centering, even after disclosure
of the other pilot. -/

noncomputable section
namespace Six.EntranceReal

open MeasureTheory Filter HeatBlocks FineDiagonal Letters Letters.Entropy
  Comparison Comparison.TwoRows Finset Set

structure Classes (ι κ E Ω : Type) [Fintype ι] [Fintype κ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace Ω] where
  e : OrthonormalBasis κ ℝ E
  row : κ → Bool
  μ : Measure Ω
  prob : IsProbabilityMeasure μ
  x : ι → E
  q : Ω → Law ι
  p : Ω → Law ι
  hq : Measurable (fun w => (q w).prob)
  hp : Measurable (fun w => (p w).prob)

namespace Classes

variable {ι κ E Ω : Type} [Fintype ι] [Fintype κ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace Ω] (a : Classes ι κ E Ω)
    (k : Constants) (v : Reference) (b : Heats)
    (m : Smoothing k b) {δ u : ℝ} (hv : Valid v δ) (hg : 5*v.g ≤ b.η₀)

def X (w : Ω) (i : ι) := a.x i - ∑ j, (a.q w).prob j • a.x j

def Q (i : κ) := offset v (a.row i)

def S (u : ℝ) (i : κ) := variance k v b u (a.row i)

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def divergence (u : ℝ) := cost a.e (a.Q v) a.μ a.p a.X (a.S k v b u)

def coarse (u : ℝ) := cost a.e (a.Q v) a.μ a.q a.X (a.S k v b u)

def score (u : ℝ) (l : Bool) :=
  ∑ i ∈ univ.filter (fun i => a.row i = l), fisher a.e (a.Q v) a.μ a.p a.X (a.S k v b u) i

theorem regular : Regular a.e (a.Q v) a.μ a.p a.X := by
  let := a.prob
  exact regular_refined _ _ _ a.p a.q a.x a.hp a.hq

theorem regular_coarse : Regular a.e (a.Q v) a.μ a.q a.X := by
  let := a.prob
  exact regular_refined _ _ _ a.q a.q a.x a.hq a.hq

omit [BorelSpace E] in
theorem score_nonneg (u : ℝ) (l : Bool) : 0 ≤ a.score k v b u l :=
  sum_nonneg fun _ _ => fisher_nonneg _ _ _ _ _ _ _

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
include hv in
theorem offset_nonneg (i : κ) : 0 ≤ a.Q v i :=
  (offset_bounds v hv (a.row i)).1

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
include hv hg m in
theorem pos (hu : u ∈ Icc b.ell 1) (i : κ) : 0 < a.S k v b u i :=
  variance_pos k v b m hv hg hu (a.row i)

include hv hg m in
theorem divergence_nonneg (hu : u ∈ Icc b.ell 1) : 0 ≤ a.divergence k v b u :=
  cost_nonneg _ _ _ _ _ _ (a.offset_nonneg v hv) (a.pos k v b m hv hg hu)

include hv hg m in
theorem score_projection (l : Bool) :
    MonotoneOn (fun u => target k v b u l ^ 2 * a.score k v b u l) (Icc b.ell 1) := by
  intro u hu t ht hut
  dsimp only [score]
  rw [mul_sum, mul_sum]
  refine sum_le_sum fun i hi => ?_
  have h := projection a.e (a.Q v) a.μ a.p a.X (a.regular v) (a.offset_nonneg v hv)
    (a.S k v b t) (a.S k v b u) (a.pos k v b m hv hg ht)
    (fun j => variance_anti k v b m hv hg (a.row j) hu ht hut) i
  have he (r : ℝ) : a.Q v i + a.S k v b r i = target k v b r l := by
    unfold Q S
    rw [(mem_filter.mp hi).2, target_eq]
  rwa [he, he] at h

include hv hg m in
theorem drop (hu : u ∈ Icc b.ell 1) :
    HasDerivAt (a.divergence k v b)
      (∑ l, rate k v b u l * a.score k v b u l) u := by
  have hc (i : κ) : ContinuousAt (fun t => -rate k v b t (a.row i)) u := by
    unfold rate EulerPath.speed EulerPath.beta
    fun_prop
  refine (cost_derivative a.e (a.Q v) a.μ a.p a.X (a.regular v) (a.offset_nonneg v hv)
    (a.S k v b) (fun t i => -rate k v b t (a.row i)) u
    (fun t i => derivative k v b t (a.row i)) hc (a.pos k v b m hv hg hu)).congr_deriv ?_
  simp only [neg_mul, sum_neg_distrib, neg_neg]
  rw [← sum_fiberwise univ a.row]
  refine sum_congr rfl fun l _ => ?_
  rw [score, mul_sum]
  exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]

end Classes
end Six.EntranceReal
