import Six.DirectSimFrame
import Six.DirectSimNoise
import Six.DirectSimJoint
import Six.DirectSimHeats

/-! Simulate the weak reading and the scaled high reading from the
actual side observation at D+4. The low observation stays at heat one. -/

noncomputable section
namespace Six.DirectSim

open MeasureTheory ProbabilityTheory Letters.Channel GaussianInputs Finset Comparison
  FrameLabel Frames TerminalRows PilotCharge LowShift
open scoped Classical

variable {n : ℕ} {P Q : Space n →ₗ[ℝ] Space n} (d : Planes.Decomposition P Q)
    (w : ℝ) (j : Bool) (x : Word n) (v : Reference) (k : Constants) (b : Heats)
    {δ a c t : ℝ}

local notation "S" => weak d w j
local notation "T" => parts d w (!j)
local notation "l" => Fintype.card S
local notation "m" => Fintype.card T
local notation "L" => lowSet x d w j v
local notation "U" => Fintype.card ((L)ᶜ : Finset _)
local notation "p" => Fintype.card L
local notation "f" => terminalAxes x (design d w j x v)
local notation "σ" => observedLow x d w j v (b.D+4) 1

def fresh (a c t : ℝ) := increment (scale d w j a c) (weakHeat d w j v k b)
  (highHeat d w j v k a c t) (b.D+4)

instance fresh_probability (a c t : ℝ) : IsProbabilityMeasure (fresh d w j v k b a c t) := by
  unfold fresh
  infer_instance

def linear (a c : ℝ) := amplify (scale d w j a c) ∘ changeFrame d w j x v

theorem linear_meas (a c : ℝ) : Measurable (linear d w j x v a c) :=
  (amplify_meas _).comp (changeFrame_noise d w j x v 1).measurable

def process (a c : ℝ) (z : Space U × Space l × Space m) :=
  linear d w j x v a c z.1 + z.2

theorem process_meas (a c : ℝ) : Measurable (process d w j x v a c) :=
  ((linear_meas d w j x v a c).comp measurable_fst).add measurable_snd

theorem process_noise (hv : Valid v δ) (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hA : a^2*(b.D+4) ≤ t+a^2*k.θ)
    (hE : c^2*(b.D+4+v.g*v.r) ≤ t) :
    MeasurePreserving (process d w j x v a c)
      ((normal U (b.D+4)).prod (fresh d w j v k b a c t)) (noises d w j v k b a c t) := by
  have hB : 0 ≤ b.D+4 := by linarith only [b.H_pos,b.D_ge]
  have hscale : ∀ i, 0 ≤ scale d w j a c i := fun _ => ite_nonneg hc ha
  have h := shifted_noise _ _ _ hB hscale (weak_margin v k b d w j hv)
    (high_margin v k b d w j hA hE)
  exact h.comp ((changeFrame_noise d w j x v (b.D+4)).prod
    (MeasurePreserving.id (fresh d w j v k b a c t)))

theorem linear_signal (a c : ℝ) (z : Space n) :
    linear d w j x v a c (project f (L)ᶜ z) =
      (weakSignal d w j z, highSignal d w j a c z) := by
  rw [linear,Function.comp_apply,changeFrame_signal]
  rfl

theorem target_simulate (hv : Valid v δ) (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hA : a^2*(b.D+4) ≤ t+a^2*k.θ)
    (hE : c^2*(b.D+4+v.g*v.r) ≤ t) :
    target d w j x v k b a c t =
      simulate σ (fresh d w j v k b a c t) (process d w j x v a c) := by
  have he (z y : Space U) : linear d w j x v a c (z+y) =
      linear d w j x v a c z + linear d w j x v a c y := by
    simp only [linear,Function.comp_apply,changeFrame_add,amplify_add]
  have hp := simulate_joint x.p.dist (normal U (b.D+4)) (normal p 1)
    (fresh d w j v k b a c t) (noises d w j v k b a c t)
    (measurable_of_finite (fun i => project f (L)ᶜ (x.X i)))
    (measurable_of_finite (fun i => lowSignal d w j x v (x.X i)))
    (linear_meas d w j x v a c) he (process_noise d w j x v k b hv ha hc hA hE)
  simp only [linear_signal] at hp
  rw [observedLow_formula]
  exact hp.symm

theorem target_info (hv : Valid v δ) (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hA : a^2*(b.D+4) ≤ t+a^2*k.θ)
    (hE : c^2*(b.D+4+v.g*v.r) ≤ t) :
    CostLow.info (target d w j x v k b a c t) ≤ CostLow.info σ := by
  rw [target_simulate d w j x v k b hv ha hc hA hE]
  exact data_processing _ _ _ (process_meas d w j x v a c)

end Six.DirectSim
