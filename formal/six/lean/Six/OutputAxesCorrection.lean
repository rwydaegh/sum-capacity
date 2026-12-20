import Six.HighOutputFacts
import Six.OutputAxesRotation
import Six.OutputAxesInnovation
import Six.OutputAxesObserved

/-! The canonical receiver pays the rotation correction with the
measured private residual power of the interfering word. -/

noncomputable section
namespace Six.OutputSecond
open Real Comparison FrameClean FrameBridge FrameLabel PilotCharge
  Letters.Channel Frames FrameCov TerminalRows MeasureTheory Canonical
open scoped ENNReal

variable {n : ℕ} {k : Constants} {v : Reference} {t : Scales k v}
    {P Q : Space n →ₗ[ℝ] Space n} {x y : Word n}
    {d : Planes.Decomposition P Q} {j : Bool}
    (T : Table t x d (width k v.g) (!j)) (U : Table t y d (width k v.g) j)
    (a : ℝ) (f : Frame) (i z : Row) (u : ℝ) {δ : ℝ}

local notation "ww" => width k v.g
local notation "G" => design d ww j y v
local notation "S" => activeSet y d ww j v
local notation "b" => MeanDegrade.count d ww j
local notation "R" => primeArrange y d ww j v
local notation "D" => OutputError.d v.g
local notation "C" => Canonical.data y k G U.s S R D t.ξ
local notation "L" => Canonical.label y G S b
local notation "I" => Canonical.letter y G S b
local notation "Z" => Canonical.privateNoise y G S b
local notation "O" => observed x y d ww j v k
local notation "A" => cleanSplit x d ww j v
local notation "B" => primeSplit x y d ww j v
local notation "CN" => (fun r => (C r,L r))
local notation "X" => (Prod.fst ∘ A ∘ O)
local notation "X₀" => (Prod.fst ∘ B ∘ O)

theorem physical_correction (hv : Valid v δ) (h : Facts T U a f i z u) :
    let μ := sample y k G U.s h.right S b
    MemLp X 2 μ → conditionalKL μ X CN 1 ≠ ∞ →
      conditionalH μ X CN 1 - conditionalH μ X₀ CN 1 ≤ OutputError.rotation k v f z := by
  intro μ hx hk
  have ht := h.hθ.trans_lt (by norm_num : (1:ℝ)/2 < 1)
  have he := h.opposite.trans U.measured.2
  have hs : Measurable CN := (data_meas y k G U.s h.right S R D t.ξ).prodMk (label_meas y G S b)
  have ho : Measurable X := ((A).measurable.comp (observed_meas x y d ww j v k)).fst
  have hj := private_joint y k G U.s h.right S b
  obtain ⟨W,M,hw,hi,hm,hm',h₁⟩ :=
    Canonical.innovation y k G U.s h.right S R D t.ξ ht (OutputError.d_pos hv.hg)
  refine paired_correction y d ww j v k U.s h.right hv.hg ht h.hB he.symm.le hs ho hx hk
    hm hm' hw hi hj ?_ ?_
  · intro r
    change ((B) (O r)).1 = _
    rw [observed_prime]
    exact h₁ r
  · intro r
    have hh := inverse_rotation x y d ww j v (O r)
    rw [observed_prime] at hh
    change ((A) (O r)).1 = FineRotation.diag (restBasis d ww j) (OutputError.cosine d ww j)
      ((B) (O r)).1 + _
    rw [observed_prime]
    exact hh

end Six.OutputSecond
