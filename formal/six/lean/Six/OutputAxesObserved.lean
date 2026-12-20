import Six.OutputAxesPhysical
import Six.OutputAxesDual
import Six.OutputAxesCanonical

/-! The inverse of the primed split turns the two private readings
into the receiver's clean observation. The residual after subtracting
the transmitted signal has the full standard Gaussian product law. -/

noncomputable section
namespace Six.OutputSecond.Canonical
open Letters Letters.Channel FrameLabel Frames Comparison PilotCharge TerminalRows
  GaussianInputs MeasureTheory ProbabilityTheory

variable {n : ℕ} (x y : Word n) {P Q : Space n →ₗ[ℝ] Space n}
    (d : Planes.Decomposition P Q) (w : ℝ) (j : Bool) (v : Reference)

local notation "r" => Fintype.card (parts d w (!j))
local notation "m" => dimA x d w (!j) v
local notation "b" => MeanDegrade.count d w j
local notation "u" => Fintype.card (parts d w j)
local notation "F" => primeSplit x y d w j v
local notation "G" => design d w j y v
local notation "H" => channels x d w j v
local notation "S" => activeSet y d w j v
local notation "R" => primeArrange y d w j v
local notation "X" => primeSignal y d w j v
local notation "Ω" => State y G S b
local notation "γ" => stdGaussian (Space m)
local notation "η" => stdGaussian (Space r)
local notation "ρ" => stdGaussian (Space b)
local notation "σ" => stdGaussian (Space u)

theorem prime_channel (z : Space n) :
    (F) ((H) z) = (X z,(G).part z) := by
  rw [← channels_apply x y,primeSplit_apply]

theorem prime_noise :
    MeasurePreserving (F).symm ((ρ).prod σ) ((η).prod γ) := by
  have hn := primeSplit_normal x y d w j v 1
  have he (k : ℕ) : normal k 1 = stdGaussian (Space k) := by simp [normal]
  rw [he,he,he,he] at hn
  exact (show MeasurePreserving F ((η).prod γ) ((ρ).prod σ) from ⟨(F).measurable,hn⟩).symm F

theorem restore_prime (z : Space n) (t : Space b) (a : Space u) :
    (F).symm (t,(show Space u from (G).part z)+a) = H z + (F).symm (t-X z,a) := by
  apply (F).injective
  rw [MeasurableEquiv.apply_symm_apply,primeSplit_add,prime_channel,
    MeasurableEquiv.apply_symm_apply]
  exact Prod.ext (add_sub_cancel _ _).symm rfl

theorem noisy_draw {Ξ : Type} [MeasurableSpace Ξ] {μ : Measure Ξ}
    {I : Ξ → y.I} {T : Ξ → Space b} {Z : Ξ → Space u}
    (hp : MeasurePreserving (fun z => (I z,T z - X (y.X (I z)),Z z)) μ
      (y.p.dist.prod ((ρ).prod σ))) :
    let O := fun z => (F).symm (T z,(show Space u from (G).part (y.X (I z)))+Z z)
    MeasurePreserving O μ (blocks x y d w j v).clean ∧
    MeasurePreserving (fun z => O z - H (y.X (I z))) μ ((η).prod γ) := by
  intro O
  let N := fun z => (F).symm (T z - X (y.X (I z)),Z z)
  have he : O = fun z => H (y.X (I z)) + N z := funext fun _ => restore_prime x y d w j v _ _ _
  have hn : MeasurePreserving (fun z => (I z,N z)) μ (y.p.dist.prod ((η).prod γ)) :=
    ((MeasurePreserving.id y.p.dist).prod (prime_noise x y d w j v)).comp hp
  rw [he]
  refine ⟨clean_draw x y d w j v (I := I) (B := Prod.fst ∘ N) (Z := Prod.snd ∘ N) hn,?_⟩
  simp only [add_sub_cancel_left]
  exact measurePreserving_snd.comp hn

variable (k : Constants)

def observed (z : Ω) : Space r × Space m :=
  (F).symm (first y k G S R z,(G).symbol (letter y G S b z) + privateNoise y G S b z)

theorem observed_meas : Measurable (observed x y d w j v k) :=
  (F).symm.measurable.comp ((first_meas y k G S R).prodMk
    (((measurable_of_finite (G).symbol).comp (letter_meas y G S b)).add (private_meas y G S b)))

theorem observed_prime (z : Ω) :
    (F) (observed x y d w j v k z) =
      (first y k G S R z,(G).symbol (letter y G S b z) + privateNoise y G S b z) :=
  (F).apply_symm_apply _

end Six.OutputSecond.Canonical
