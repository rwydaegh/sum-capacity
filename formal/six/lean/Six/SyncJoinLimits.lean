import Six.SyncJoinQuantize
import Six.SyncJoinExit

/-! Continuity of the actual initial and terminal values of the
synchronized flow, using separate quantizations of the two sources. -/

noncomputable section
namespace Six.SyncJoin

open MeasureTheory ProbabilityTheory Letters Letters.Channel Real Sync Filter
open scoped Topology

variable {Ω Ξ Ω' Ξ' : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    [MeasurableSpace Ω'] [MeasurableSpace Ξ']
    {μ : Measure Ω} {ν : Measure Ξ} {μ' : Measure Ω'} {ν' : Measure Ξ'}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [IsProbabilityMeasure μ'] [IsProbabilityMeasure ν']
    {n m : ℕ}

section Preserving

variable {f : Ω → Ω'} (hf : MeasurePreserving f μ μ')

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure μ'] in
include hf in
theorem H_comp {x : Ω' → Space n} (hx : Measurable x) :
    H μ (x ∘ f) = H μ' x := by
  rw [H, H, ← entropy_map μ hf.measurable hx, hf.map_eq]

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure μ'] in
include hf in
theorem moment_comp {x : Ω' → Space n} (hx : Measurable x) (i : Fin n) :
    moment μ (x ∘ f) i = moment μ' x i := by
  have hm : Measurable (fun ω => (x ω i)^2) := by fun_prop
  exact hf.hasLaw.integral_comp hm.aestronglyMeasurable

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure μ'] in
include hf in
theorem exit_comp {x : Ω' → Space n} {y : Ω' → Space m} (hx : Measurable x) (hy : Measurable y)
    (P S : Fin n → ℝ) (w : ℝ) :
    exitValue μ (x ∘ f) (y ∘ f) P S w = exitValue μ' x y P S w := by
  unfold exitValue
  change H μ (join (units S x) (units (fun _ => w) y) ∘ f) - _ = _
  rw [H_comp hf (join_meas (units_meas S hx) (units_meas _ hy))]
  simp only [moment_comp hf hx]

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure μ'] in
include hf in
theorem heated_comp {x : Ω' → Space n} {y : Ω' → Space m} (hx : Measurable x) (hy : Measurable y)
    (P S : Fin n → ℝ) (T : Fin m → ℝ) :
    heatedPsi μ (x ∘ f) (y ∘ f) P S T = heatedPsi μ' x y P S T := by
  unfold heatedPsi
  change H μ (join (units S x) (units T y) ∘ f) + _ - _ = _
  rw [H_comp hf (join_meas (units_meas S hx) (units_meas T hy))]
  simp only [moment_comp hf hx]

end Preserving

def fstMap (n m : ℕ) : Space (n+m) →L[ℝ] Space n :=
  (ContinuousLinearMap.fst ℝ (Space n) (Space m)).comp (unstack n m).toContinuousLinearMap

def sndMap (n m : ℕ) : Space (n+m) →L[ℝ] Space m :=
  (ContinuousLinearMap.snd ℝ (Space n) (Space m)).comp (unstack n m).toContinuousLinearMap

namespace Setup

variable (s : Setup n m) {X : Ω → Space (n+m)} {Z : Ξ → Space (n+m)}
  {U : ℕ → Sample μ (n+m)} {V : ℕ → Sample ν (n+m)}

def summed (X : Ω → Space (n+m)) (Z : Ξ → Space (n+m)) (p : Ω × Ξ) := s.low (X p.1) (Z p.2)
def sideSum (X : Ω → Space (n+m)) (Z : Ξ → Space (n+m)) (p : Ω × Ξ) := s.high (X p.1) (Z p.2)

def highPower (ν : Measure Ξ) (Z : Ξ → Space (n+m)) :=
  ∑ i : Fin m, moment ν Z (Fin.natAdd n i)

def start (μ : Measure Ω) (ν : Measure Ξ) (X : Ω → Space (n+m)) (Z : Ξ → Space (n+m)) :=
  heatedPsi (μ.prod ν) (s.summed X Z) (s.sideSum X Z) s.P s.t (fun _ => s.d) -
    m*log (s.q+s.d) - s.q/(s.q+s.d)*(highPower (n := n) (m := m) ν Z - m)

def finish (μ : Measure Ω) (X : Ω → Space (n+m)) (lam : ℝ) :=
  exitValue μ (fstMap n m ∘ X) (sndMap n m ∘ X) s.P (fun _ => s.T) (s.kStar lam)

theorem sample_start (x : Sample μ (n+m)) (z : Sample ν (n+m)) (lam : ℝ) :
    s.start μ ν x.draw z.draw = startingEntropy s.hd s.hdq lam s.L x.word z.word := by
  have hp := x.law.prod z.law
  have he : highPower (n := n) (m := m) ν z.draw = Wpower (n := n) (m := m) z.word := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Sample.draw, moment_comp z.law (measurable_of_finite _), moment, Entropy.Law.integral_dist]
    rfl
  rw [entry, start, he]
  exact congrArg (fun r => r - m*log (s.q+s.d) - s.q/(s.q+s.d)*(Wpower (n := n) (m := m) z.word - m))
    (heated_comp hp (measurable_of_finite (s.first x.word z.word))
      (measurable_of_finite (s.last x.word z.word)) _ _ _)

omit [IsProbabilityMeasure μ] in
theorem sample_finish (x : Sample μ (n+m)) (lam : ℝ) :
    s.finish μ x.draw lam = endingEntropy s.hd s.hdq lam s.L x.word := by
  rw [ending]
  exact exit_comp x.law (measurable_of_finite (left (n := n) (m := m) x.word))
    (measurable_of_finite (right (n := n) (m := m) x.word)) _ _ _

theorem finite_start (hx : Approx μ X (fun l => (U l).draw))
    (hz : Approx ν Z (fun l => (V l).draw)) (lam : ℝ) :
    Tendsto (fun l => startingEntropy s.hd s.hdq lam s.L (U l).word (V l).word)
      atTop (𝓝 (s.start μ ν X Z)) := by
  have h := hx.pull (measurePreserving_fst (ν := ν))
  have g := hz.pull (measurePreserving_snd (μ := μ))
  have hl : Approx (μ.prod ν) (s.summed X Z) (fun l => s.summed (U l).draw (V l).draw) :=
    (h.linear (fstMap n m)).add ((g.linear (fstMap n m)).linear (HeatBlocks.rootMap (axes n) s.a))
  have hr : Approx (μ.prod ν) (s.sideSum X Z) (fun l => s.sideSum (U l).draw (V l).draw) :=
    (h.linear (sndMap n m)).add (g.linear (√s.q • sndMap n m))
  have hw : Tendsto (fun l => highPower (n := n) (m := m) ν (V l).draw)
      atTop (𝓝 (highPower (n := n) (m := m) ν Z)) :=
    tendsto_finsetSum _ fun i _ => hz.coord _
  simp_rw [← sample_start s _ _ lam]
  exact ((hl.entry hr s.P s.t (fun _ => s.d)).sub_const _).sub
    ((hw.sub_const (m : ℝ)).const_mul (s.q/(s.q+s.d)))

theorem finite_finish (hx : Approx μ X (fun l => (U l).draw)) (lam : ℝ) :
    Tendsto (fun l => endingEntropy s.hd s.hdq lam s.L (U l).word)
      atTop (𝓝 (s.finish μ X lam)) := by
  simp_rw [← sample_finish s _ lam]
  exact (hx.linear (fstMap n m)).exit (hx.linear (sndMap n m)) _ _ _

end Setup
end Six.SyncJoin
