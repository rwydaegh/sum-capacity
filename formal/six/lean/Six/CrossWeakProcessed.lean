import Six.CrossWeakImage
import Six.CrossWeakRestore

/-!
# Processing an interfering pair

The independent shift consists of the desired user's signal and
the unused diagonal noises. It is the same in both experiments.
-/

noncomputable section
namespace Six.CrossWeak

open MeasureTheory ProbabilityTheory Letters.Channel GaussianInputs FrameLabel DirectSim
  Comparison Frames FrameCov FrameBridge HeatBlocks WeakNoise TerminalRows
open scoped Classical RealInnerProductSpace

variable {n : ℕ} (x y : Word n) (k : Constants) (v : Reference) (b : Heats)
    (d : Planes.Decomposition (low x v.g) (low y v.g))
    (j : Bool) (u : ℝ) {δ : ℝ}

local notation "w" => width k v.g
local notation "T" => parts d w (!j)
local notation "U" => parts d w j
local notation "A" => weak d w (!j)
local notation "X" => own x y (!j)
local notation "Y" => own x y j
local notation "a" => dA k v b
local notation "c₀" => dE v b
local notation "L" => unused d w j k v b
local notation "M" => route d w j a u

def resident (i : (X).I) :=
  (weakSignal d w (!j) ((X).X i), take U
    (fun r => highFactor d w a c₀ r * ⟪FrameLabel.direct d w j r,(X).X i⟫))

def interfering (i : (Y).I) :=
  (weakSignal d w j ((Y).X i), highSignal d w j a c₀ ((Y).X i))

def source := emit (Y).p.dist (before d w j k v b) (interfering x y k v b d j)

def background := emit (X).p.dist L (resident x y k v b d j)

instance background_prob : IsProbabilityMeasure (background x y k v b d j) := by
  unfold background emit
  apply (Measure.isProbabilityMeasure_map_iff _).mpr
  · infer_instance
  · exact (((measurable_of_finite (resident x y k v b d j)).comp measurable_fst).add
      measurable_snd).aemeasurable

local notation "I" => source x y k v b d j
local notation "J" => background x y k v b d j

def crossedLaw := emit ((X).p.dist.prod (Y).p.dist)
  ((normal (Fintype.card A) (VB k v b)).prod (LowAxes.block U (totalProfile d w k v b)))
  (fun p => resident x y k v b d j p.1 + M (interfering x y k v b d j p.2))

def baseLaw := emit (X).p.dist
  ((LowAxes.block A (weakProfile d k v b)).prod (LowAxes.block U (targetHigh d w k v b)))
  (resident x y k v b d j)

theorem processed_before (hv : Valid v δ) (hf : Fits b v.g) (hu : u^2 = v.g) :
    shift ((I).map M) J = crossedLaw x y k v b d j u := by
  have hh := emit_add (Y).p.dist (X).p.dist (before d w j k v b) L _
    (measurable_of_finite (interfering x y k v b d j)) (measurable_of_finite (resident x y k v b d j))
    (route_meas d w j a u) (route_add d w j a u) (before_add d w j k v b hv hf hu)
  exact hh

theorem processed_after (hv : Valid v δ) (hf : Fits b v.g) (hu : u^2 = v.g) :
    shift ((after d w j k v b).map M) J = baseLaw x y k v b d j :=
  emit_rest (X).p.dist (after d w j k v b) L _
    (measurable_of_finite (resident x y k v b d j)) (route_meas d w j a u)
    (after_add d w j k v b hv hf hu)

theorem targetProfile :
    LowAxes.block (parts d w (!j)) (targetHigh d w k v b) =
      gaussian (DirectSim.basis (Fintype.card (parts d w (!j))))
        (highHeat d w j v k a c₀ (b.d/2)) := by
  unfold LowAxes.block
  congr 1
  funext i
  simp only [targetHigh,highHeat,FrameCleanRef.shared,Finset.mem_filter,Finset.mem_univ,true_and]

theorem target_pair :
    (target d w j Y v k b a c₀ (b.d/2)).fst =
      emit (Y).p.dist ((LowAxes.block (weak d w j) (weakProfile d k v b)).prod
        (LowAxes.block T (targetHigh d w k v b))) (interfering x y k v b d j) := by
  have he := emit_fst (Y).p.dist (noises d w j v k b a c₀ (b.d/2))
    (measurable_of_finite (interfering x y k v b d j))
    (fun i => lowSignal d w j Y v ((Y).X i)) (measurable_of_finite _)
    (normal (Fintype.card (lowSet Y d w j v)) 1)
  refine he.trans ?_
  unfold noises
  rw [← targetProfile]
  rfl

end Six.CrossWeak
