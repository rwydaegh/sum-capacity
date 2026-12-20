import Six.HighCalibrate
import Six.HighBand

/-! # Constants for the local variance and mismatch estimates -/

noncomputable section
namespace Six.SyncJoin.Setup

open Real Sync SyncComplement Set SyncSeparation

def posteriorPrice (G : ℝ) :=
  max (max 47600000 (max (G*47600000) (G*2*fixedBand.lowRate)))
    (max (max fixedBand.fastRate fixedBand.lowRate) (max 1 G))

theorem fixed_calibration :
    ∃ G : ℝ, 0 ≤ G ∧ (∀ w ∈ central, |bump w| ≤ G) ∧
      Nonempty (Calibration 7000 (posteriorPrice G)) := by
  obtain ⟨G,hG,hb⟩ := exists_bump_bound wide_compact wide_pos
  refine ⟨G,hG,?_,calibrate _ _⟩
  intro w hw
  have he : w ∈ wide := by
    refine ⟨le_trans ?_ hw.1,hw.2.trans (log_le_log (by norm_num) (by norm_num))⟩
    exact log_nonpos (by norm_num) (by norm_num)
  simpa only [log_exp] using hb _ (wide_exp he)

theorem posterior_bounds (G : ℝ) :
    max 47600000 (max (G*47600000) (G*2*fixedBand.lowRate)) ≤ posteriorPrice G ∧
    max fixedBand.fastRate fixedBand.lowRate ≤ posteriorPrice G ∧
    max 1 G ≤ posteriorPrice G :=
  ⟨le_max_left _ _,(le_max_left _ _).trans (le_max_right _ _),
    (le_max_right _ _).trans (le_max_right _ _)⟩

end Six.SyncJoin.Setup
