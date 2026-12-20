import Six.OutputAxesObserved
import Six.OutputErrorSeedHigh
import Six.OutputErrorSeedNoise

/-! The canonical observation has the physical law. On the extended
trial, subtracting the transmitted signal recovers standard noise in
both receiver blocks, jointly with the original message. -/

noncomputable section
namespace Six.OutputSecond.Canonical
open Letters Letters.Channel FrameLabel Frames Comparison PilotCharge TerminalRows
  GaussianInputs MeasureTheory ProbabilityTheory OutputError.Pilot

variable {n : ℕ} (x y : Word n) {P Q : Space n →ₗ[ℝ] Space n}
    (d : Planes.Decomposition P Q) (w : ℝ) (j : Bool) (v : Reference) (k : Constants)
    (s : Labels y k (design d w j y v))
    {i u : Row} (h : PilotCharge.Record y k (design d w j y v) s v i u)

local notation "r" => Fintype.card (parts d w (!j))
local notation "m" => dimA x d w (!j) v
local notation "b" => MeanDegrade.count d w j
local notation "G" => design d w j y v
local notation "H" => channels x d w j v
local notation "S" => activeSet y d w j v
local notation "R" => primeArrange y d w j v
local notation "Ω" => State y G S b
local notation "γ" => stdGaussian (Space m)
local notation "η" => stdGaussian (Space r)
local notation "O" => observed x y d w j v k
local notation "p" => lifted y k G s h S b
local notation "μ" => extendedLaw y G S b
local notation "ν" => sample y k G s h S b
local notation "Y" => message y G S b

theorem seeded_joint (hθ : 0 < k.θ) :
    MeasurePreserving (fun z => (Y z,O (p z) - H (y.X (Y z)))) μ
      (y.p.dist.prod ((η).prod γ)) := by
  let A := fun z => first y k G S R (p z) - primeSignal y d w j v (y.X (Y z))
  let Z := privateNoise y G S b ∘ p
  let N := fun z => (primeSplit x y d w j v).symm (A z,Z z)
  have he (z) : O (p z) - H (y.X (Y z)) = N z := by
    rw [observed,true_part y k G s h S]
    erw [restore_prime,add_sub_cancel_left]
    rfl
  simp_rw [he]
  exact ((MeasurePreserving.id y.p.dist).prod (prime_noise x y d w j v)).comp
    (seed_first y k G s h S R hθ)

theorem seeded_output (hθ : 0 < k.θ) :
    MeasurePreserving (O ∘ p) μ (blocks x y d w j v).clean ∧
    MeasurePreserving (fun z => O (p z) - H (y.X (Y z))) μ ((η).prod γ) := by
  have hh := noisy_draw x y d w j v (I := Y)
    (T := first y k G S R ∘ p) (Z := privateNoise y G S b ∘ p)
    (seed_first y k G s h S R hθ)
  have he : O ∘ p = fun z => (primeSplit x y d w j v).symm
      (first y k G S R (p z),(G).part (y.X (Y z)) + privateNoise y G S b (p z)) := by
    funext z
    rw [Function.comp_apply,observed,true_part y k G s h S]
  rw [he]
  refine ⟨hh.1,?_⟩
  have he' (z) := congrFun he z
  change MeasurePreserving (fun z => (O ∘ p) z - H (y.X (Y z))) _ _
  simp_rw [he']
  exact hh.2

theorem clean_output (hθ : 0 < k.θ) :
    MeasurePreserving O ν (blocks x y d w j v).clean := by
  have ho := observed_meas x y d w j v k
  have hp := lifted_law y k G s h S b
  refine ⟨ho,?_⟩
  rw [← hp.map_eq,Measure.map_map ho hp.measurable]
  exact (seeded_output x y d w j v k s h hθ).1.map_eq

theorem seeded_active (hθ : 0 < k.θ) :
    MeasurePreserving (fun z => (O (p z)).2 - (H (y.X (Y z))).2) μ γ :=
  measurePreserving_snd.comp (seeded_output x y d w j v k s h hθ).2

end Six.OutputSecond.Canonical
