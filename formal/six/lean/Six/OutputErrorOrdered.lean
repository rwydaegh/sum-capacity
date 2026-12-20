import Six.LowConditional
import Six.TerminalDrop

/-! # The loss paid by the selected pilot coordinates

Keep both the unit residual reading and the other unit pilot readings.
The loss from heating the selected coordinates alone is bounded by the
terminal charge for heating the whole pilot.
-/

noncomputable section
namespace Six.OutputError.Pilot

open Letters Letters.Channel GaussianInputs MeasureTheory ProbabilityTheory InformationTheory
  Real HeatBlocks PilotCharge LowConditional LowDisintegrate TerminalSegment Finset
open scoped ENNReal ProbabilityTheory RealInnerProductSpace

variable {n : ℕ} (x : Word n) (F : Design x)

local notation "I" => Fin F.dimK ⊕ Fin F.dimV
local notation "e" => terminalAxes x F

variable (q : Fin F.dimK → ℝ) (A : Finset (Fin F.dimK ⊕ Fin F.dimV)) {p t : ℝ}

local notation "Q" => terminalQ x F q

def heat (t : ℝ) (i : I) := if i ∈ A then t else 1

def pilotLaw (t : ℝ) := joint e x.p x.X A (heat x F A t)

instance pilot_probability (t : ℝ) : IsProbabilityMeasure (pilotLaw x F A t) := by
  unfold pilotLaw
  infer_instance

def pilotCost (p t : ℝ) :=
  2 * (LowDisintegrate.conditionalKL (pilotLaw x F A t) (GaussianInputs.normal (Fintype.card A) (p+t))).toReal

theorem pilot_cost (hq : ∀ i, 0 ≤ q i) (hp : ∀ i ∈ A, Q i = p) (ht : 0 < t) :
    pilotCost x F A p t = TerminalSegment.conditional e x.p x.X Q (heat x F A t) A := by
  have hs (i) : 0 < heat x F A t i := by unfold heat; split <;> positivity
  have hq' : ∀ i, 0 ≤ Q i := by rintro (i|i); exact hq i; exact le_rfl
  refine LowConditional.normal e x.p x.X Q A _ hs
    (fun i => add_pos_of_nonneg_of_pos (hq' i) (hs i)) ?_
  exact fun i hi => by rw [hp i hi,heat,ite_eq_left hi]

theorem pilot_cost_drop (hq : ∀ i, 0 ≤ q i) (hp : ∀ i ∈ A, Q i = p)
    (ha : ∀ i, Sum.inr i ∉ A) (ht : 0 < t) (ht' : t ≤ 1) :
    pilotCost x F A p t - pilotCost x F A p 1 ≤
      FramePilotRef.atHeat x F q t - FramePilotRef.atHeat x F q 1 + 2*lateBonus x F t 1 := by
  let S := terminalHeat x F t
  let T := heat x F A t
  have hs : ∀ i, 0 < S i := by rintro (i|i); exact ht; exact one_pos
  have hu : ∀ i, 0 < T i := by intro i; unfold T heat; split <;> positivity
  have hq' : ∀ i, 0 ≤ Q i := by rintro (i|i); exact hq i; exact le_rfl
  have hd : ∀ i, 0 ≤ T i - S i := by
    rintro (i|i)
    · apply sub_nonneg.mpr
      change t ≤ (if Sum.inl i ∈ A then t else 1)
      split <;> first | exact le_rfl | exact ht'
    · simp [T,S,heat,terminalHeat,ha]
  obtain ⟨_,_,hh⟩ := segment_drop e x.p x.X Q S (fun i => T i - S i) hd hs
    (fun i => add_pos_of_nonneg_of_pos (hq' i) (hs i))
  have hsum : (fun i => S i + (T i - S i)) = T := by funext i; ring
  have hm : D e x.p x.X Q T ≤ D e x.p x.X Q S := by
    rw [hsum] at hh
    apply sub_nonneg.mp
    rw [← hh]
    exact sum_nonneg (fun i _ => mul_nonneg (hd i) (J_nonneg _ _ _ _ _ _))
  have he : heat x F A 1 = raise T A (1-t) := by
    funext i
    by_cases hi : i ∈ A <;> simp [T,heat,raise,hi]
  have hw : raise T A (1-t) = terminalHeat x F 1 := by
    rw [← he,terminalHeat_one]
    funext i
    simp [heat]
  rw [pilot_cost x F q A hq hp ht,pilot_cost x F q A hq hp one_pos,he,
    change_heat e x.p x.X Q T A (sub_nonneg.mpr ht') hu,hw,← terminal_drop]
  exact sub_le_sub hm le_rfl

theorem law_formula (t : ℝ) :
    pilotLaw x F A t =
      (x.p.dist.prod ((GaussianInputs.normal (Fintype.card (Aᶜ : Finset I)) 1).prod
        (GaussianInputs.normal (Fintype.card A) t))).map
          (fun z => (FrameLabel.project e Aᶜ (x.X z.1) + z.2.1,
            FrameLabel.project e A (x.X z.1) + z.2.2)) :=
  two_heats e x.p x.X A _ (fun _ hi => ite_eq_right (mem_compl.mp hi)) (fun _ hi => ite_eq_left hi)

end Six.OutputError.Pilot
