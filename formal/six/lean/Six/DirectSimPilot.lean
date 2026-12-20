import Six.DirectSimLaw
import Six.HotAugment

/-! The shared pilot uses a single ambient Gaussian. Its components on
the own high axes and the common low axes are independent. -/

noncomputable section
namespace Six.DirectSim

open MeasureTheory ProbabilityTheory Letters.Channel GaussianInputs Concatenation
  Comparison FrameLabel Frames TerminalRows PilotCharge HeatBlocks FineRotation Real
open scoped Classical RealInnerProductSpace

section Orthogonal

variable {n : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (f : OrthonormalBasis ι ℝ (Space n)) (A : Finset ι)
    (e : OrthonormalBasis κ ℝ (Space n)) (T : Finset κ)
    (B : ℝ)

theorem independent_cross (h : ∀ i ∈ T, ∀ j ∈ A, ⟪e i,f j⟫ = 0) :
    MeasurePreserving (fun z => (project e T (√B • z), project f A (√B • z)))
      (stdGaussian (Space n)) ((normal (Fintype.card T) B).prod (normal (Fintype.card A) B)) := by
  let g := project e T ∘ restore f A
  have hg : Measurable g :=
    (project e T).continuous_of_finiteDimensional.measurable.comp (restore_meas f A)
  have he : ∀ z, g (project f Aᶜ z) = project e T z := restore_project f A e T h
  have hp := from_complement f A B hg he (project_normal e T B)
  have hm := (hp.prod (MeasurePreserving.id (normal (Fintype.card A) B))).comp (split_normal f A B)
  have heq : Prod.map g id ∘ LowAxes.split f A =
      fun z => (project e T z,project f A z) := by
    funext z
    exact Prod.ext (he z) rfl
  rw [heq] at hm
  exact hm.comp (show MeasurePreserving (fun z : Space n => √B • z)
    (stdGaussian (Space n)) (normal n B) from ⟨measurable_id.const_smul (√B),rfl⟩)

end Orthogonal

section Independent

variable {N M P : ℕ} {u : Space N → Space M} {g : Space N → Space P}
    {ρ ρ' ν : Measure (Space M)} {κ κ' η : Measure (Space P)}
    [IsProbabilityMeasure ρ] [IsProbabilityMeasure ρ'] [IsProbabilityMeasure κ]
    [IsProbabilityMeasure κ']

theorem add_independent
    (hp : MeasurePreserving (fun z => (u z,g z)) (stdGaussian (Space N)) (ρ.prod κ))
    (hs : MeasurePreserving (fun z => z.1 + z.2) (ρ.prod ρ') ν)
    (hl : MeasurePreserving (fun z => z.1 + z.2) (κ.prod κ') η) :
    MeasurePreserving (fun z : Space N × Space M × Space P =>
      (u z.1 + z.2.1, g z.1 + z.2.2))
      ((stdGaussian (Space N)).prod (ρ'.prod κ')) (ν.prod η) :=
  ((hs.prod hl).comp (regroup_law ρ κ ρ' κ')).comp (hp.prod (MeasurePreserving.id _))

end Independent

variable {n : ℕ} {P Q : Space n →ₗ[ℝ] Space n} (d : Planes.Decomposition P Q)
    (w : ℝ) (j : Bool) (x : Word n) (v : Reference) (k : Constants)
    {a c t : ℝ}

local notation "T" => parts d w (!j)
local notation "m" => Fintype.card T
local notation "L" => lowSet x d w j v
local notation "p" => Fintype.card L
local notation "e" => FrameLabel.direct d w (!j)
local notation "f" => terminalAxes x (design d w j x v)

def pilotHeat (a : ℝ) (i : Fin m) := (scale d w j a 0 i)^2*k.θ

theorem pilot_noise (ha : 0 ≤ a) :
    MeasurePreserving (fun z => (highSignal d w j a 0 (√k.θ • z),
      lowSignal d w j x v (√k.θ • z))) (stdGaussian (Space n))
      ((gaussian (basis m) (pilotHeat d w j k a)).prod (normal p k.θ)) := by
  have hscale : ∀ i, 0 ≤ scale d w j a 0 i := fun _ => ite_nonneg le_rfl ha
  exact ((scale_normal (B := k.θ) _ hscale).prod (MeasurePreserving.id _)).comp
    (independent_cross f L e T k.θ (high_outside d w j x v))

theorem pilot_heat_add (a c t : ℝ) :
    (fun i => pilotHeat d w j k a i + highHeat d w j v k 0 c t i) =
      highHeat d w j v k a c t := by
  funext i
  unfold pilotHeat highHeat scale
  split <;> ring

theorem pilot_increment (ha : 0 ≤ a) (ht : 0 ≤ t) (hc : c^2*(v.g*v.r) ≤ t) :
    MeasurePreserving (fun z : Space n × Space m × Space p =>
        (highSignal d w j a 0 (√k.θ • z.1) + z.2.1,
         lowSignal d w j x v (√k.θ • z.1) + z.2.2))
      ((stdGaussian (Space n)).prod ((gaussian (basis m) (highHeat d w j v k 0 c t)).prod
        (normal p (1-k.θ))))
      ((gaussian (basis m) (highHeat d w j v k a c t)).prod (normal p 1)) := by
  have h₁ (i : Fin m) : 0 ≤ pilotHeat d w j k a i :=
    mul_nonneg (sq_nonneg _) k.θ_nonneg
  have h₂ (i : Fin m) : 0 ≤ highHeat d w j v k 0 c t i :=
    ite_nonneg (sub_nonneg.mpr hc) (add_nonneg ht (mul_nonneg (sq_nonneg _) k.θ_nonneg))
  have hs := FineBlock.gaussian_add (basis m) _ _ h₁ h₂
  rw [pilot_heat_add] at hs
  have hl := HotAugment.normal_add p k.θ_nonneg (sub_nonneg.mpr k.θ_le)
  rw [add_sub_cancel] at hl
  exact add_independent (u := fun z => highSignal d w j a 0 (√k.θ • z))
    (g := fun z => lowSignal d w j x v (√k.θ • z)) (pilot_noise d w j x v k ha) hs hl

end Six.DirectSim
