import Six.HighFixed
import Six.SyncJoinUniform

/-! # A single posterior bound covers both receivers and all dimensions -/

noncomputable section
namespace Six.SyncJoin.Setup

open Real Sync SyncComplement SyncSeparation

def caps {G : ℝ} (C : Calibration 7000 (posteriorPrice G))
    (hg : 0 ≤ G) (hb : ∀ w ∈ central, |bump w| ≤ G) : Caps C.base fixedBand := by
  obtain ⟨hl,hm,hu⟩ := posterior_bounds G
  exact ⟨G,posteriorPrice G,hg,(le_max_left _ _).trans hu,C.size,C.profile,
    (le_max_left _ _).trans hm,(le_max_right _ _).trans hm,(le_max_left _ _).trans hl,
    (le_max_right _ _).trans hu,(le_max_left _ _).trans ((le_max_right _ _).trans hl),
    (le_max_right _ _).trans ((le_max_right _ _).trans hl),
    fun w hw => (le_abs_self _).trans (hb w hw)⟩

end Six.SyncJoin.Setup
