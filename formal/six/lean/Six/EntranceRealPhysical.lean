import Six.EntranceRealShift
import Six.EntranceRealParts
import Six.EntranceRealMasked
import Six.RealStopBase

/-! The actual observation is the sum of an offset known from the
refined label and the embedded residual of the two centered symbols.
The pilot draw in the private coordinates cancels exactly against
the corresponding component of the moving signal. -/

noncomputable section
namespace Six.EntranceReal.Measured

open MeasureTheory ProbabilityTheory Letters.Channel GaussianInputs Real
  Comparison Comparison.TwoRows FrameLabel FrameClean MeanDegrade DirectSim RealFlow
  HeatBlocks FineRotation HighShared
open scoped Classical RealInnerProductSpace

private theorem put_back {m : ℕ} (X Y Z H N : Space m) :
    X + Y + Z + N = H + Z + (X - H + Y + N) := by abel

variable {n : ℕ} {k : Constants} {v : Reference} {t : Scales k v}
    {P Q : Space n →ₗ[ℝ] Space n} {x y : Word n}
    {d : Planes.Decomposition P Q} {w : ℝ} {j : Bool}
    {T : Table t x d w (!j)} {U : Table t y d w j}
    (D : T.PilotDraw) (F : U.PilotDraw) (a : ℝ) (b : Heats) (u : ℝ)

local notation "A" => T.disclosure.experiment
local notation "B" => U.disclosure.experiment
local notation "I" => Frames.active d w (!j)
local notation "q" => Fintype.card (↥(I) ⊕ Fin 0)
local notation "W" => (T.disclosure.experiment.Ω × U.disclosure.experiment.Ω) × Space q
local notation "E" => FrameLabel.direct d w (!j)
local notation "G" => design d w (!j) x v
local notation "H" => design d w j y v
local notation "σ" => Stop.axes d w (!j) x v
local notation "R" => Stop.assigned d w (!j)
local notation "β" => extend R (fun _ => 1) (amp k v b u)
local notation "S" => extend R (MeanDegrade.kept d w k v) (variance k v b u)
local notation "M" => movingWord T F a
local notation "X" => Stop.baseWord D F a

theorem base_mask (z : W) :
    X z = masked d w j a (x.X ((A).msg z.1.1)) (y.X ((B).msg z.1.2))
      (√k.θ • D.ξ z.1.1) (DirectSim.replace d w j k.θ (F.ξ z.1.2) z.2) := rfl

theorem base_pilot (z : W) :
    (σ (X z)).1 = MeanDegrade.split (MeanDegrade.slots d w (!j))
      ((G).pilot (T.pilotWord D.ξ z.1.1)) +
        (a • weakMap d w j (weakSignal d w j (y.X ((B).msg z.1.2))),
         a • lowArrange d w j y v (lowSignal d w j y v (U.pilotWord F.ξ z.1.2))) := by
  rw [base_mask]
  apply Prod.ext
  · exact private_masked d w j x v a _ _ _ _
  · rw [low_masked d w j x y v,map_add (lowSignal d w j y v),replace_low]
    unfold FrameClean.Table.pilotWord
    rw [map_add (lowSignal d w j y v)]
    rfl

set_option maxHeartbeats 550000 in
theorem base_part (z : W) :
    (G).part (X z - M z) = (G).part (x.X ((A).msg z.1.1)) +
      a • (show Space (G).dimV from insertion d w (!j) (restriction d w j
        ((H).part (y.X ((B).msg z.1.2)) - U.directMean z.1.2))) := by
  rw [map_sub,base_mask,high_masked d w j x y v,movingWord,map_smul,inserted]
  unfold freshHigh warmNoise
  erw [add_sub_assoc,← smul_sub,add_sub_add_left_eq_sub,one_smul,one_smul,
    map_sub (restriction d w j),map_sub (insertion d w (!j))]
  rfl

theorem physical_pilot (z : W × Space n) :
    (σ (X z.1 - M z.1 + diag E β (M z.1) + rootMap E S z.2)).1 =
      (shiftData D F a b u z).1 := by
  have hb (t : d.Index) (ht : R t = none) : β t = 1 := by simp only [RealFlow.extend,ht]
  rw [axes_add,Prod.fst_add,pilot_velocity d w (!j) x v _ _ _ hb,base_pilot,pilot_heat]
  rw [add_assoc]
  rfl

theorem physical_part (z : W × Space n) :
    (G).part (X z.1 - M z.1 + diag E β (M z.1) + rootMap E S z.2) =
      (shiftData D F a b u z).2 + physicalResidual T U a b u z := by
  rw [map_add,map_add,base_part,part_heat]
  exact put_back _ _ _ (T.directMean z.1.1.1) _

theorem physical_output (z : W × Space n) :
    X z.1 - M z.1 + diag E β (M z.1) + rootMap E S z.2 =
      shift D F a b u z + insertHigh d w (!j) (physicalResidual T U a b u z) := by
  apply (σ).injective
  apply Prod.ext
  · exact (physical_pilot D F a b u z).trans ((congrArg Prod.fst
      (shift_axes D F a b u z).symm).trans
        (pilot_insert d w (!j) x v (shift D F a b u z) (physicalResidual T U a b u z)).symm)
  · let V := physicalResidual T U a b u z
    let Y := shift D F a b u z
    have h₁ : (shiftData D F a b u z).2 = (G).part Y :=
      congrArg Prod.snd (shift_axes D F a b u z).symm
    have h₂ : V = (G).part (insertHigh d w (!j) V) := (inserted d w (!j) x v V).symm
    exact (physical_part D F a b u z).trans
      ((congrArg₂ (· + ·) h₁ h₂).trans (map_add (G).part Y (insertHigh d w (!j) V)).symm)

end Six.EntranceReal.Measured
