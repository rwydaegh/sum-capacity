import Six.OutputErrorProduct
import Six.OutputErrorJoint
import Six.OutputErrorDirectLetter
import Six.OutputAxesObserved
import Six.OutputAxesDecode
import Six.OutputAxesInverse

/-! # The reading map on the two physical sender samples

The extra high pilot is singled out from the disclosed variables.
The private reading together with the direct letter determines the
shared output. The signed amplitude only changes the other block.
-/

noncomputable section
namespace Six.OutputError.Reading

open Letters Letters.Channel MeasureTheory ProbabilityTheory Smoothed Real
  PilotCharge Comparison Frames FrameLabel OutputSecond OutputSecond.Canonical
  Six.OutputError.Gaussian FineRotation
open scoped ENNReal ProbabilityTheory RealInnerProductSpace Classical

section

variable {K I U B A E : Type} [MeasurableSpace K] [MeasurableSpace I]
    [MeasurableSpace U] [MeasurableSpace B] [MeasurableSpace A] [MeasurableSpace E]

def detach : (((K × (U × B × A)) × I) × E) ≃ᵐ ((((K × I) × U × A) × E) × B) :=
  ⟨⟨fun z => ((((z.1.1.1,z.1.2),z.1.1.2.1,z.1.1.2.2.2),z.2),z.1.1.2.2.1),
    fun z => (((z.1.1.1.1,z.1.1.2.1,z.2,z.1.1.2.2),z.1.1.1.2),z.1.2),
    fun _ => rfl,fun _ => rfl⟩,
    (((measurable_fst.fst.fst.prodMk measurable_fst.snd).prodMk
      (measurable_fst.fst.snd.fst.prodMk measurable_fst.fst.snd.snd.snd)).prodMk
      measurable_snd).prodMk measurable_fst.fst.snd.snd.fst,
    ((measurable_fst.fst.fst.fst.prodMk (measurable_fst.fst.snd.fst.prodMk
      (measurable_snd.prodMk measurable_fst.fst.snd.snd))).prodMk
      measurable_fst.fst.fst.snd).prodMk measurable_fst.snd⟩

end

variable {n : ℕ} (x y : Word n) {P Q : Space n →ₗ[ℝ] Space n}
    (d₀ : Planes.Decomposition P Q) (w : ℝ) (r : Bool) (v : Reference) (k : Constants)
    (s : Labels y k (design d₀ w r y v))
    (t : Labels x k (design d₀ w (!r) x v)) (a ξ : ℝ)

local notation "F" => design d₀ w (!r) x v
local notation "G" => design d₀ w r y v
local notation "S" => activeSet y d₀ w r v
local notation "b" => MeanDegrade.count d₀ w r
local notation "B" => Space b
local notation "m" => dimA x d₀ w (!r) v
local notation "A" => Space (Fintype.card (parts d₀ w r))
local notation "E" => Space (Fintype.card (AngleTerminal.indices d₀ w))
local notation "U" => Space (Fintype.card ((S)ᶜ : Finset (Fin (PilotCharge.Design.dimK G))))
local notation "e" => restBasis d₀ w r
local notation "R" => primeArrange y d₀ w r v
local notation "Ω" => Base y G S
local notation "Ξ" => Direct x F
local notation "Φ" => Ξ × State y G S b
local notation "Δ" => ((Ω × Ξ) × B) × B
local notation "β" => A × U × A
local notation "λ₀" => (Tag x F × U × A) × E
local notation "O" => OutputSecond.Canonical.observed x y d₀ w r v k
local notation "C" => data y k G s S R (d v.g) ξ
local notation "H" => restSplit d₀ w r
local notation "A₀" => cleanSplit x d₀ w r v
local notation "D" => d v.g
local notation "τ" => (1-k.θ)
local notation "Y" => (R ∘ Pilot.cleanHigh y k G S ∘ (@Prod.fst (Pilot.CleanState y G S) A) ∘ (@Prod.fst Ω Ξ))

def record := paired (Pilot.scaledMean y k G s S (1+ξ/4)) (Pilot.cleanSide y k G S)
def raw (z : β) := diag e (sine d₀ w r) (pairedPart d₀ w r z.2.2)
def aid (z : β) := diag e (sine d₀ w r) (pairedPart d₀ w r (√(1+ξ/4) • z.1))
def reconstruct (z : λ₀) := diag e (sine d₀ w r) (pairedPart d₀ w r (√(1+ξ/4) • z.1.2.2))

def kept (z : β × Ξ) : λ₀ :=
  ((z.2.1,z.1.2.1,z.1.1),(H ((F).symbol z.2.2)).2 + a • ResidualProject.project d₀ w r z.1.2.2)

def incoming (z : Φ) := (A₀ (O z.2)).1

def perturbed (z : Φ) := incoming x y d₀ w r v k z +
  a⁻¹ • ((H ((F).symbol z.1.2)).1 - directMean x d₀ w r v k t z.1.1)

def reported (z : Φ) :=
  (((z.1.1.1,C z.2),z.1.1.2),(H ((show Space (Fintype.card (parts d₀ w (!r))) from (F).symbol z.1.2) + a • (O z.2).1)).2)

local notation "T" => record y d₀ w r v k s ξ
local notation "W" => withLetter T (@id (β × Ξ))
local notation "L" => kept x y d₀ w r v a
local notation "N" => reconstruct x y d₀ w r v ξ
local notation "Z" => reported x y d₀ w r v k s a ξ

theorem raw_meas : Measurable (raw y d₀ w r v) :=
  (diag e _).measurable.comp ((pairedPart d₀ w r).continuous_of_finiteDimensional.measurable.comp
    measurable_snd.snd)

theorem aid_meas : Measurable (aid y d₀ w r v ξ) :=
  (diag e _).measurable.comp ((pairedPart d₀ w r).continuous_of_finiteDimensional.measurable.comp
    (measurable_fst.const_smul (√(1+ξ/4))))

theorem reconstruct_meas : Measurable N :=
  (diag e _).measurable.comp ((pairedPart d₀ w r).continuous_of_finiteDimensional.measurable.comp
    (measurable_fst.snd.snd.const_smul (√(1+ξ/4))))

theorem kept_meas : Measurable L :=
  (measurable_snd.fst.prodMk (measurable_fst.snd.fst.prodMk measurable_fst.fst)).prodMk
    (((H).measurable.comp ((measurable_of_finite (F).symbol).comp measurable_snd.snd)).snd.add
      (((ResidualProject.project d₀ w r).continuous_of_finiteDimensional.measurable.comp
        measurable_fst.snd.snd).const_smul a))

theorem incoming_meas : Measurable (incoming x y d₀ w r v k) :=
  ((A₀).measurable.comp ((observed_meas x y d₀ w r v k).comp measurable_snd)).fst

theorem incoming_eq (z : Δ) :
    incoming x y d₀ w r v k (switch z) =
    diag e (cosine d₀ w r) (clean τ Y z) + raw y d₀ w r v (T z.1.1.1) := by
  rw [incoming,inverse_rotation x y d₀ w r v,observed_prime]
  rfl

theorem perturbed_eq (z : Φ) :
    perturbed x y d₀ w r v k t a z =
      incoming x y d₀ w r v k z + directResidual x d₀ w r v k t a z.1 := by
  rw [perturbed,direct_eq]

theorem reported_eq (z : Δ) :
    detach (Z (switch z)) = side τ D Y (L ∘ W) z := by
  have he (o : Space (Fintype.card (parts d₀ w (!r))) × Space m) : (H o.1).2 = ResidualProject.project d₀ w r ((primeSplit x y d₀ w r v) o).2 :=
    (sharedDecode_apply x d₀ w r v o).symm.trans (sharedDecode_prime x d₀ w r v y o)
  have hh (z : State y G S b) :
      (H (O z).1).2 = ResidualProject.project d₀ w r (Pilot.cleanSide y k G S z.1.1.1).2 := by
    rw [he,observed_prime]
    rfl
  rw [reported,restSplit_add,restSplit_smul,Prod.snd_add,Prod.smul_snd,hh]
  rfl

end Six.OutputError.Reading
