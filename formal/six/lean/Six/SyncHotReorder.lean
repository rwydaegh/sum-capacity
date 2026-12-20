import Six.SyncHotReorderIndex
import Six.SyncHotReorderCost

/-! Reorder the two projections of a stacked signal in the actual
order of the pilot and side maps. This does not require the signal
to be the image of a particular code. -/

noncomputable section
namespace Six.SyncHot

open MeasureTheory ProbabilityTheory Letters.Channel GaussianInputs Finset
  FrameLabel PilotCharge SyncJoin HotAxes MeanDegrade
open scoped Classical RealInnerProductSpace

variable {n : ℕ} (x : Word n) (d : Design x)
    (A : Finset (Fin d.dimK ⊕ Fin d.dimV)) (hA : ∀ i, Sum.inr i ∉ A)

local notation "S" => lowPositions A
local notation "m" => Fintype.card (highSet x d A)
local notation "v" => Design.dimV d
local notation "e" => SyncJoin.axes (d.dimK+d.dimV)
local notation "L" => unnumber A S (position_mem A)
local notation "U" => unnumber Aᶜ (S)ᶜ (position_compl A)
local notation "F" => sideSplit x d A hA

def sideOrder : Space (Fintype.card (↥((S)ᶜ : Finset (Fin (d.dimK+d.dimV))))) ≃ᵐ
    Space (m+v) :=
  ((U).toMeasurableEquiv.trans F).trans (pack m v)

theorem sideOrder_add (z y : Space (Fintype.card (↥((S)ᶜ : Finset (Fin (d.dimK+d.dimV)))))) :
    sideOrder x d A hA (z+y) = sideOrder x d A hA z + sideOrder x d A hA y := by
  change pack m v (F (U (z+y))) = pack m v (F (U z)) + pack m v (F (U y))
  rw [map_add,side_add]
  exact map_add (unstack m v).symm _ _

theorem sideOrder_normal (t : ℝ) :
    MeasurePreserving (sideOrder x d A hA)
      (normal (Fintype.card (↥((S)ᶜ : Finset (Fin (d.dimK+d.dimV))))) t) (normal (m+v) t) :=
  (stack_noise m v t).comp ((side_normal x d A hA t).comp (normal_iso U t))

theorem low_read (z : Space (d.dimK+d.dimV)) :
    (L).toMeasurableEquiv (project e S z) = lowMap x d A hA z := by
  obtain ⟨y,rfl⟩ := stacked x d z
  exact (unnumber_project x d A S (position_mem A) y).trans
    ((low_signal x d A hA y).trans (low_apply x d A hA _ _).symm)

theorem side_read (z : Space (d.dimK+d.dimV)) :
    sideOrder x d A hA (project e (S)ᶜ z) = sideMap x d A hA z := by
  obtain ⟨y,rfl⟩ := stacked x d z
  change pack m v (F (U (project e (S)ᶜ (stack (d.pilot y) (d.part y))))) = _
  rw [unnumber_project,side_signal,side_apply]
  rfl

variable {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : Ω → Space (d.dimK+d.dimV)}

theorem reorder (hx : Measurable X) (P H : ℝ) :
    hot μ (project e S ∘ X) (project e (S)ᶜ ∘ X) P H =
      hot μ (lowMap x d A hA ∘ X) (sideMap x d A hA ∘ X) P H := by
  have hl := (project e S).continuous_of_finiteDimensional.measurable.comp hx
  have hu := (project e (S)ᶜ).continuous_of_finiteDimensional.measurable.comp hx
  have h := hot_congr (L).toMeasurableEquiv (sideOrder x d A hA) (map_add L)
    (sideOrder_add x d A hA) (normal_iso L) (sideOrder_normal x d A hA) μ hl hu P H
  have h₁ : (L).toMeasurableEquiv ∘ (project e S ∘ X) = lowMap x d A hA ∘ X :=
    funext fun ω => low_read x d A hA (X ω)
  have h₂ : sideOrder x d A hA ∘ (project e (S)ᶜ ∘ X) = sideMap x d A hA ∘ X :=
    funext fun ω => side_read x d A hA (X ω)
  rwa [h₁,h₂] at h

end Six.SyncHot
