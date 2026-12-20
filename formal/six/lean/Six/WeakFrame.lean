import Six.WeakOutput
import Six.FrameLabel

/-!
# The weak output in the two receiver frames

In the first frame the weak block has tag (false,true). The labels
reverse in the second frame. Both blocks have variance s + g + t in
the output reference. Increasing this to t + V costs nothing.
-/

noncomputable section
namespace Six.WeakNoise

open Letters.Channel GaussianInputs MeasureTheory ProbabilityTheory Comparison
  FrameBridge FrameCov Frames Finset
open scoped Classical

variable {n : ℕ} (x y : Word n) (k : Constants) (v : Reference)
    (d : Planes.Decomposition (low x v.g) (low y v.g))
    (j : Bool) (a : ℝ) {δ : ℝ}

def weakSet := univ.filter (fun i => tag d (width k v.g) i = (j,!j))

def axes := FrameLabel.direct d (width k v.g) (!j)

def R (i : d.Index) :=
  let p := tag d (width k v.g) i
  if j then FrameOutput.reference v p.2 p.1 else FrameOutput.reference v p.1 p.2

def own := if j then y else x
def other := if j then x else y

def D := if j then FrameOutput.D₂ x y k v d a else FrameOutput.D₁ x y k v d a

local notation "S" => weakSet x y k v d j
local notation "e" => axes x y k v d j
local notation "H" => (v.s+v.g+v.t)

theorem divergence : FrameOutput.divergence (own x y j) (other x y j) e v.g a
    (R x y k v d j) = D x y k v d j a := by
  cases j <;> rfl

theorem hvalue (hg : 0 < v.g) :
    FrameOutput.reference v false true = H := by
  rw [FrameOutput.reference, PhasePrice.H, PhasePrice.C, PhasePrice.P0, mul_add,
    mul_one, mul_div_cancel₀ _ hg.ne']
  ring

theorem constant (hg : 0 < v.g) : ∀ i ∈ S, R x y k v d j i = H := by
  intro i hi
  have he := (mem_filter.mp hi).2
  rw [R,he]
  cases j <;> exact hvalue v hg

def received := output (own x y j) (other x y j) e S v.g a

def extra (V : ℝ) := V - v.s - v.g

theorem start {B C : Type} [MeasurableSpace B] [MeasurableSpace C]
    (ν : Measure B) [IsProbabilityMeasure ν]
    (G : Space (Fintype.card ↥(Sᶜ : Finset d.Index)) × B → C)
    (hG : Measurable G) (hv : Valid v δ) {V : ℝ} (hV : v.s + v.g ≤ V) :
    ∃ γ, IsProbabilityMeasure γ ∧
      LowTransport.Plan (read (received x y k v d j a) ν G (extra v V))
        (normal (Fintype.card S) (v.t+V)) γ ∧
      Integrable (fun z => ‖z.1.1-z.2‖^2) γ ∧ LowTransport.cost γ ≤ H * D x y k v d j a := by
  have hq : 0 < H := (FrameOutput.reference_pos v hv false true).trans_eq (hvalue v hv.hg)
  have he : 0 ≤ extra v V := by unfold extra; linarith
  have hr : ∀ i, 0 < R x y k v d j i := by
    intro i
    unfold R
    dsimp only
    split <;> exact FrameOutput.reference_pos v hv _ _
  have hh := initial ν (own x y j) (other x y j) e S v.g a (R x y k v d j) G hG
    hv.hg hq he hr (constant x y k v d j hv.hg)
  rw [divergence, show H+extra v V = v.t+V by unfold extra; ring] at hh
  exact hh

end Six.WeakNoise
