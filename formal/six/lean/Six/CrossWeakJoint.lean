import Six.CrossWeakChain
import Six.CrossWeakProcessed

/-!
# From a Gaussian coupling of the interfering word to a joint receiver comparison

The input cost is taken at the interfering sender. It is measured
separately on the weak and high blocks, before applying the squared
gain and the uniform bound on the other two scales.
-/

noncomputable section
namespace Six.CrossWeak

open MeasureTheory ProbabilityTheory Letters.Channel GaussianInputs FrameLabel DirectSim
  Comparison Frames FrameCov FrameBridge HeatBlocks WeakNoise TerminalRows
open scoped Classical RealInnerProductSpace

variable {n : ℕ} (x y : Word n) (k : Constants) (v : Reference) (b : Heats)
    (d : Planes.Decomposition (low x v.g) (low y v.g))
    (j : Bool) (a u : ℝ) {δ : ℝ}

local notation "w" => width k v.g
local notation "T" => parts d w (!j)
local notation "B" => weak d w j
local notation "X" => own x y (!j)
local notation "Y" => own x y j
local notation "L" => unused d w j k v b
local notation "M" => route d w j (dA k v b) u
local notation "R" => supplement d w (!j) k v b
local notation "G" => processHigh d w (!j) k v b
local notation "I" => source x y k v b d j
local notation "J" => background x y k v b d j
local notation "Z" => target d w (!j) X v k b (dA k v b) (dE v b) (b.d/2)

theorem total_block :
    LowAxes.block (parts d w (!j)) (totalProfile d w k v b) =
      gaussian (DirectSim.basis (Fintype.card (parts d w (!j))))
        (totalHeat d w j k v b) := by
  unfold LowAxes.block
  congr 1
  funext i
  simp only [totalProfile,totalHeat,middleHeat,weakProfile,FrameCleanRef.shared,
    Finset.mem_filter,Finset.mem_univ,true_and]

set_option maxHeartbeats 450000 in
theorem change_laws (hv : Valid v δ) {K : ℝ} (h : Move (crossedLaw x y k v b d j u) (baseLaw x y k v b d j) K) :
    Move (rotatedLaw x y k v b d j u) (Z).fst K := by
  rw [target_pair]
  unfold rotatedLaw interfering
  rw [← total_block]
  simp_rw [high_take,switched_take]
  unfold crossedLaw baseLaw interfering resident at h
  simp_rw [route_signal j x y k v b d u hv] at h
  unfold switchedHigh at h
  cases j <;> exact h

theorem joint (hv : Valid v δ) (hf : Fits b v.g) (ha : a^2 = v.g) (hu : u^2 = v.g)
    (hc : Capped v.g 8 x y) (i z : Row) (hD : z.D = D x y k v d j a) (hT : 0 ≤ z.T)
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {P Q : Ω → Space (Fintype.card B) × Space (Fintype.card T)}
    (hp : MeasurePreserving P μ I) (hq : MeasurePreserving Q μ (after d w j k v b))
    (hi : Integrable (fun ω => ‖(P ω).1 - (Q ω).1‖^2) μ)
    (hj : Integrable (fun ω => ‖(P ω).2 - (Q ω).2‖^2) μ) :
    Move (WeakNoise.read (received x y k v d (!j) u) R G (extra v (WeakNoise.variance k v b)))
      (Z).fst (2 * (64 * weakError v (common x y k v d) i z +
        (3 * v.g^2 * (∫ ω, ‖(P ω).1 - (Q ω).1‖^2 ∂μ) +
          5 * (∫ ω, ‖(P ω).2 - (Q ω).2‖^2 ∂μ)))) := by
  have he := (Move.map_of_cost M (route_meas _ _ _ _ _) (route_add _ _ _ _ _)
    (route_bound d w j k v b hv hu) hp hq hi hj).shift J
  rw [processed_before x y k v b d j u hv hf hu,
    processed_after x y k v b d j u hv hf hu] at he
  exact (physical x y k v b d j a u hv hf ha hu hc i z hD hT).trans
    (change_laws x y k v b d j u hv he)

end Six.CrossWeak
