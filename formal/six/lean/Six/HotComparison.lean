import Six.HotActual
import Six.LowActual

/-!
# Changing the high observation after heating the low coordinates

In the two laws below, the observation of the low coordinates is
unchanged. The other coordinates use the actual word in the first
law and the selected label means with Gaussian residuals in the second.
-/

noncomputable section
namespace Six.HotDraw

open Letters.Channel PilotCharge MeasureTheory ProbabilityTheory Comparison
  HotAxes HotAugment CostLow
open scoped ENNReal ProbabilityTheory Classical

variable {n : ℕ} (x : Word n) (k : Constants) (d : Design x) (s : Labels x k d)
    {v : Reference} {i j : Row} (h : Record x k d s v i j)
    (A : Finset (Fin d.dimK ⊕ Fin d.dimV)) (hA : ∀ i, Sum.inr i ∉ A)
    (D : ℝ)

local notation "F" => pilotSplit x d A hA

theorem signal_target (B t : ℝ) :
    HotAugment.add (x.p.dist.map (signal x d F)) B B t = target x d A hA B t := by
  rw [HotAugment.add,NoisyDisclosure.append_map x.p.dist _
    (f := fun z => z.1 + z.2) (measurable_of_finite (signal x d F))
    (measurable_fst.add measurable_snd)]
  rfl

def source :=
  LowConditional.joint (terminalAxes x d) x.p x.X A (fun i => if i ∈ A then D else D+4)

theorem measured (hθ : 0 < k.θ) (hD : 1 ≤ D) :
    (source x d A D).snd = (replacement x k d s h F D).snd ∧
    info (source x d A D) ≤ info (replacement x k d s h F D) +
      ENNReal.ofReal ((1+v.g*v.r) * (∫ y, deviation x k d s 1 y ∂law x k d)/2) := by
  have hh := cost x k d s h F D (pilot_normal x d A hA k.θ) (pilot_add x d A hA) hθ hD
  rw [signal_target] at hh
  refine ⟨?_,(info_eq x d A hA (D+4) D).le.trans hh.2⟩
  refine Eq.trans ?_ hh.1
  rw [← joint_map x d A hA (D+4) D,Measure.snd,Measure.snd,
    Measure.map_map measurable_snd ((sideSplit x d A hA).measurable.prodMap measurable_id)]
  rfl

end Six.HotDraw

namespace Six.TerminalRows

open Letters.Channel PilotCharge MeasureTheory ProbabilityTheory Comparison Frames
  FrameClean FrameLabel CostLow HotAxes HotDraw Finset
open scoped ENNReal ProbabilityTheory Classical

variable {n : ℕ} {P R : Space n →ₗ[ℝ] Space n} (x : Word n) (a : Planes.Decomposition P R)
    (w : ℝ) (j : Bool) (v : Reference)

local notation "F" => design a w j x v
local notation "A" => lowSet x a w j v

theorem selected : ∀ l, Sum.inr l ∉ A := by
  intro l hl
  exact (mem_filter.mp hl).2

variable {k : Constants} {t : Scales k v}
    (T : Table t x a w j) (i z : Row)
    (h : PilotCharge.Record x k (design a w j x v) T.s v i z) (D : ℝ)

def upperLaw := replacement x k F T.s h
  (pilotSplit x F A (selected x a w j v)) D

theorem hot_change (hD : 1 ≤ D) (hc : i.D₁ = T.dev 1) :
    (observedLow x a w j v (D+4) D).snd = (upperLaw x a w j v T i z h D).snd ∧
    info (observedLow x a w j v (D+4) D) ≤ info (upperLaw x a w j v T i z h D) +
      ENNReal.ofReal ((1+v.g*v.r)*i.D₁/2) := by
  rw [hc]
  exact HotDraw.measured x k F T.s h A (selected x a w j v) D t.θ_pos hD

end Six.TerminalRows
