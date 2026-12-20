import Six.OutputErrorResidual
import Six.OutputSecondPartner
import Six.OutputErrorPartial
import Six.OutputAxesCanonical

/-! # The two coordinate costs used by the receiver estimate

Projecting the finite posterior residual selects exactly the private
part of its variance. Matched axes preserve the high noise energy,
and unmatched axes have zero energy.
-/

noncomputable section
namespace Six.OutputError.Pilot

open Letters Letters.Channel MeasureTheory ProbabilityTheory Smoothed Real
  PilotCharge Comparison Finset OutputSecond FrameLabel Frames MeanDegrade
open scoped ENNReal ProbabilityTheory RealInnerProductSpace Classical

variable {n : ℕ} (x y : Word n) {P Q : Space n →ₗ[ℝ] Space n}
    (a : Planes.Decomposition P Q) (w : ℝ) (r : Bool) (v : Reference)

local notation "F" => design a w r y v
local notation "m" => dimA x a w (!r) v
local notation "b" => MeanDegrade.count a w r
local notation "h" => Fintype.card (parts a w r)
local notation "c" => MeanDegrade.count a w (!r)
local notation "q" => Fintype.card (AngleTerminal.indices a w)
local notation "A" => activePart x a w r v
local notation "J" => activePartner x a w r v
local notation "e" => activeBasis x a w (!r) v
local notation "D" => (FrameCleanRef.shared a w r)ᶜ

theorem private_norm (z : Space h) : ‖A z‖^2 ≤ ‖z‖^2 := by
  let R := perm (partSlots a w r)
  have he : ‖(partSplit a w r z).1‖^2 + ‖(partSplit a w r z).2‖^2 = ‖z‖^2 := by
    rw [← SyncJoin.stack_sq]
    change ‖(SyncJoin.unstack c q).symm (SyncJoin.unstack c q (R z))‖^2 = _
    rw [ContinuousLinearEquiv.symm_apply_apply,LinearIsometryEquiv.norm_map]
  rw [activePart_norm,← he]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem private_project (z : Space h) :
    ‖A z‖^2 = ∑ i ∈ D, ⟪(F).basis i,z⟫^2 := by
  obtain ⟨u,hu⟩ := (coordinates y F).surjective (WithLp.toLp 2 (0,z))
  have hz : (F).part u = z := congrArg (fun w => (WithLp.ofLp w).2) hu
  rw [activePart_norm x a w r v z,← hz,FrameCleanRef.other_sq a w r y v,EuclideanSpace.real_norm_sq_eq,
    ← Equiv.sum_comp (Fintype.equivFin (active a w (!r)))]
  exact sum_congr rfl fun i _ => congrArg (·^2) (partSplit_left y a w r v u i)

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {X H : Ω → Space (MeanDegrade.count a w r)}

theorem partner_energy (hX : MemLp (J ∘ X) 2 μ) (hH : MemLp (J ∘ H) 2 μ)
    (hg : 0 < v.g) (hn : ∀ l, (∫ z, ((H z - X z) l)^2 ∂μ) ≤ 1+d v.g)
    (l : Frames.active a w (!r)) :
    ‖(coord e hH - coord e hX) l‖^2 ≤ 1+d v.g := by
  rw [← coord_sub e hH hX,axis_energy]
  change (∫ z, ⟪e l,J (H z)-J (X z)⟫^2 ∂μ) ≤ _
  simp_rw [← map_sub,activePartner_inner]
  by_cases hp : paired w l.val.val = true
  · simp only [partnerCoord,dite_eq_left hp]
    exact hn _
  · simp only [partnerCoord,dite_eq_right hp,zero_pow (by decide : 2 ≠ 0),integral_zero]
    exact add_nonneg zero_le_one (d_pos hg).le

variable (k : Constants) {i j : Row}
    (s : Labels y k (design a w r y v)) (t : PilotCharge.Record y k (design a w r y v) s v i j)

theorem private_cost :
    (∫ z, ‖A (errorLetter y k F s z)‖^2 ∂hotJoint y k F s t) =
      ∫ z, partEnergy y k F s D z ∂PilotCharge.law y k F :=
  letter_cost y k F s t A D (private_project x y a w r v)

end Six.OutputError.Pilot
