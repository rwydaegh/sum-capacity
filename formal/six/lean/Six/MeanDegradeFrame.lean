import Six.MeanDegradeEnergy
import Six.HotPair

/-! Identification of the endpoint energies with the two rows of the
actual frame. In each formula the high observation comes from the
sender named by the subscript. -/

noncomputable section
namespace Six.MeanDegrade

open MeasureTheory ProbabilityTheory Letters.Channel Real AngleGeometry AngleBridge
  AngleTerminal Comparison FrameCov Comparison.TwoRows FrameClean FrameBridge Frames

variable {n : ℕ} (x y : Word n) (k : Constants) (v : Reference)
    (d : Planes.Decomposition (low x v.g) (low y v.g))
    {δ : ℝ} (hv : Valid v δ) (a : ℝ) {t : Scales k v}
    (T : Table t x d (width k v.g) false) (U : Table t y d (width k v.g) true)
    (i : Row) (b : Heats)

local notation "w" => width k v.g
local notation "f" => common x y k v d
local notation "r" => firstRow x y k v d hv a T i
local notation "z" => secondRow x y k v d hv a U i

theorem energy₁ :
    entranceEnergy T.disclosure.experiment k v (highAxis d w false) b =
      terminalEnergy k v f r b false + terminalEnergy k v f r b true := by
  have hn : (r).n = Fintype.card (active d w false) := by
    rw [Fintype.card_coe,active_card]
    rfl
  have hd : (f).nE = T.disclosure.experiment.dim :=
    congrArg Nat.cast (shared_card d w).symm
  refine energy_eq _ _ _ _ _ hv _ _ hn hd ?_ ?_ rfl
  · have hh := active_sum d w false (fun u _ => axisPower x u)
    simp only [Bool.not_false,Bool.false_eq_true,ite_false] at hh
    exact congrArg (fun p => p-(r).n*PhasePrice.P0 v.g v.s) hh
  · exact congrArg (fun p => v.g*p-(f).nE*v.z) (shared_power x d w false).symm

theorem energy₂ :
    entranceEnergy U.disclosure.experiment k v (highAxis d w true) b =
      terminalEnergy k v f z b false + terminalEnergy k v f z b true := by
  have hn : (z).n = Fintype.card (active d w true) := by
    rw [Fintype.card_coe,active_card]
    rfl
  have hd : (f).nE = U.disclosure.experiment.dim :=
    congrArg Nat.cast (shared_card d w).symm
  refine energy_eq _ _ _ _ _ hv _ _ hn hd ?_ ?_ rfl
  · have hh := active_sum d w true (fun _ u => axisPower y u)
    simp only [Bool.not_true,ite_true] at hh
    exact congrArg (fun p => p-(z).n*PhasePrice.P0 v.g v.s) hh
  · exact congrArg (fun p => v.g*p-(f).nE*v.z) (shared_power y d w true).symm

end Six.MeanDegrade
