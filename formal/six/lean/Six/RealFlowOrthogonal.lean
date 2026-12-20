import Six.RealFlowRefresh
import Six.RealFlowMixed

/-! The moving signal is orthogonal to the physical residual.
The shared moving coordinate is the old posterior mean. Its
orthogonality therefore survives the extra disclosure. -/

noncomputable section
namespace Six.EntranceReal.RealFlow

open MeasureTheory ProbabilityTheory Letters.Channel GaussianInputs Comparison PilotCharge
  FrameLabel Frames DirectSim HighShared Real FrameClean
open scoped ENNReal ProbabilityTheory Classical RealInnerProductSpace

variable {n : ℕ} {k : Constants} {v : Reference} {t : Scales k v}
    {P Q : Space n →ₗ[ℝ] Space n} {x y : Word n}
    {d : Planes.Decomposition P Q} {w : ℝ} {j : Bool}

section Own
variable (U : Table t y d w j)

local notation "G" => design d w j y v
local notation "e" => U.disclosure.experiment

def directResidual (z : (e).Ω) := (G).part (y.X ((e).msg z)) - U.directMean z

theorem symbol_lp :
    MemLp ((G).symbol ∘ ((G).code ∘ (e).msg)) 2 (e).law := by
  have hh : MemLp (G).symbol 2 ((e).law.map ((G).code ∘ (e).msg)) := by
    exact (memLp_two_iff_integrable_sq_norm (measurable_of_finite _).aestronglyMeasurable).mpr
      Integrable.of_finite
  exact hh.comp_of_map (((measurable_of_finite _).comp (e).msg_meas).aemeasurable)

theorem directMean_lp : MemLp U.directMean 2 (e).law :=
  (symbol_lp U).condExp (by norm_num)

theorem directResidual_center : Center (e).law (directResidual U) := by
  let X := (G).symbol ∘ ((G).code ∘ (e).msg)
  have he (ω : (e).Ω) : X ω = (G).part (y.X ((e).msg ω)) := (G).signal _
  have hx : MemLp X 2 (e).law := symbol_lp U
  have hr : directResidual U = fun ω => X ω - (e).law[X | (e).labels] ω := by
    funext ω
    rw [directResidual,← he]
    rfl
  rw [hr]
  refine ⟨hx.sub (directMean_lp U),?_⟩
  rw [integral_sub (hx.integrable (by norm_num)) integrable_condExp,
    integral_condExp (e).le,sub_self]

end Own

variable {U : Table t y d w j} (F : U.PilotDraw) (a : ℝ)

local notation "G" => design d w j y v
local notation "e" => U.disclosure.experiment
local notation "I" => Frames.active d w (!j)
local notation "q" => Fintype.card (↥(I) ⊕ Fin 0)
local notation "N" => normal q k.θ
local notation "m" => Fintype.card (parts d w (!j))
local notation "S" => FrameCleanRef.shared d w (!j)

def sharedMap (d : Planes.Decomposition P Q) (w : ℝ) (j : Bool) (a : ℝ) :=
  a • ((insertion d w (!j)).comp (restriction d w j)).toContinuousLinearMap

local notation "L" => sharedMap d w j a

set_option maxHeartbeats 850000 in
theorem shared_orthogonal (r : Fin m) :
    (∫ z, (a * freshHigh F z r) * (L (directResidual U z.1)) r ∂(e).law.prod N) = 0 := by
  by_cases hr : r ∈ S
  · have he (z : (e).Ω × Space q) : a * freshHigh F z r = (L (U.directMean z.1)) r := by
      let p := y.X ((e).msg z.1) + DirectSim.replace d w j k.θ (F.ξ z.1) z.2
      let u := FrameLabel.project (FrameLabel.direct d w (!j)) (parts d w (!j)) p
      let x := insertion d w (!j) (restriction d w j (U.directMean z.1))
      change a * (FineRotation.diag (DirectSim.basis m) (DirectSim.scale d w j 1 0) u +
        (1 : ℝ) • x) r = (a • x) r
      rw [one_smul,PiLp.add_apply,HighShared.diag_apply,DirectSim.scale,ite_eq_left hr,
        zero_mul,zero_add,PiLp.smul_apply,smul_eq_mul]
    let B : Space (G).dimV →L[ℝ] ℝ := (EuclideanSpace.proj r).comp L
    have hi : MemLp (fun z => B (U.directMean z)) 2 (e).law :=
      (directMean_lp U).continuousLinearMap_comp B
    have hm : Measurable[(e).labels] (fun z => B (U.directMean z)) :=
      B.continuous.measurable.comp U.direct_known
    have hh := MeanCov.orthogonal (e).le (symbol_lp U) hi hm B
    change (∫ z, B (U.directMean z) *
      B (((G).symbol ∘ ((G).code ∘ (e).msg)) z - U.directMean z) ∂(e).law) = 0 at hh
    simp only [Function.comp_apply,Design.signal] at hh
    simp only [he]
    rw [integral_fun_fst (fun z => (L (U.directMean z)) r * (L (directResidual U z)) r),
      probReal_univ,one_smul]
    exact hh
  · have he (z : (e).Ω) : (L (directResidual U z)) r = 0 := by
      change (a • inject d w (!j) (restriction d w j (directResidual U z))) r = 0
      rw [PiLp.smul_apply,HighShared.outside d w (!j) _ hr,smul_zero]
    simp only [he,mul_zero,integral_zero]

private theorem center_coord {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {l : ℕ} {X : Ω → Space l} (hx : Center μ X) (r : Fin l) :
    Center μ (fun z => X z r) := by
  refine ⟨MeanCov.coord hx.1 r,?_⟩
  exact ((EuclideanSpace.proj r).integral_comp_comm (hx.1.integrable (by norm_num))).trans
    ((congrArg (EuclideanSpace.proj r) hx.2).trans (map_zero _))

set_option maxHeartbeats 850000 in
private theorem mixed_vector {Ω Ω' W : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [MeasurableSpace W] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ρ : Measure Ω'} [IsProbabilityMeasure ρ] {η : Measure W} [IsProbabilityMeasure η]
    {l p : ℕ} (X : Ω → Space l) (Y : Ω' → Space l) (Q : Ω' × W → Space l)
    (H : Space p →L[ℝ] Space l) (r : Fin l) (a : ℝ)
    (hx : Center μ X) (hy : MemLp Y 2 ρ) (hq : MemLp Q 2 (ρ.prod η))
    (he : (∫ z, (a * Q z r) * Y z.1 r ∂ρ.prod η) = 0) :
    (∫ z, (a * Q (z.1.1.2,z.1.2) r) *
      (X z.1.1.1 + Y z.1.1.2 + H z.2) r
      ∂((μ.prod ρ).prod η).prod (stdGaussian (Space p))) = 0 := by
  have hz : Center (stdGaussian (Space p)) H := (standard_center p).linear H
  have hf : MemLp (fun z => a * Q z r) 2 (ρ.prod η) := (MeanCov.coord hq r).const_mul a
  exact mixed_zero (f := fun z => a * Q z r) (a := fun z => X z r)
    (b := fun z => Y z r) (c := fun z => H z r) hf (center_coord hx r) (MeanCov.coord hy r)
    (center_coord hz r) he

variable (T : Table t x d w (!j))

local notation "A" => T.disclosure.experiment

set_option maxHeartbeats 1100000 in
theorem physical_orthogonal (H : Space n →L[ℝ] Space m) (r : Fin m) :
    (∫ z, (a * freshHigh F (z.1.1.2,z.1.2) r) *
      ((show Space m from directResidual T z.1.1.1) + L (directResidual U z.1.1.2) + H z.2) r
      ∂(((A).law.prod (e).law).prod N).prod (stdGaussian (Space n))) = 0 := by
  exact mixed_vector (μ := (A).law) (ρ := (e).law) (η := N)
    (l := m) (p := n) (directResidual T) (fun z => L (directResidual U z)) (freshHigh F)
    H r a (directResidual_center T) ((directResidual_center U).1.continuousLinearMap_comp L)
    (freshHigh_lp F) (shared_orthogonal F a r)

end Six.EntranceReal.RealFlow
