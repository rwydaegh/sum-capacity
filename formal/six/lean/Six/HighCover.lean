import Six.HighInterval
import Six.HighSchedule
import Six.SyncJoinObserved

/-! # Bounds for every coordinate on the full integration interval -/

noncomputable section
namespace Six.SyncJoin.Setup.Schedule

open Real Sync Set Filter SyncComplement

variable {B R : ℝ} {C : Calibration B R} (u : Schedule C)
  {n m : ℕ} (s : Setup n m)

structure Cover : Prop extends u.Fits s where
  start_ratio : s.d/s.q < exp (-u.r)
  control : ∀ i, Extended u.r (s.P i) s.T (s.t i) s.d s.q

namespace Cover

variable {u s} (h : u.Cover s)
local notation "l" => C.margin.lam

include h in
theorem inside : patch u.r ⊆ s.span := by
  intro w hw
  exact ((log_lt_iff_lt_exp (div_pos s.hd (s.hd.trans_le s.hdq))).mpr
    h.start_ratio).trans_le hw.1

include h in
theorem high (w : ℝ) :
    highNoise s.d (s.d/s.q) (fun z => l*bump z) w ≤ ceiling l :=
  top_bound s.hd s.hdq C.margin.hlam.le h.total w

include h in
theorem direct (w : ℝ) (hw : w ∈ patch u.r) (i : Fin (n+m)) :
    s.directHeat l w i ≤ ceiling l := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · have hm := ((h.control j).heat w hw).1
    have hz := lt_of_lt_of_le (by unfold lowerHeat; positivity : 0 < lowerHeat u.r) hm
    have ht := (s.ht j).trans (s.htT j)
    have hq := Sync.h_bound (s.hp j) ht hz
    rw [directHeat,run,full,L,cat_left]
    have hn : s.T ≤ 1 := h.time.trans_le u.hT'.le
    have hp := ((le_div_iff₀ (s.hp j)).mp hq).trans hn
    rw [mul_comm] at hp
    exact hp.trans (by unfold ceiling; linarith only [exp_pos l])
  · rw [directHeat,run,full,L,cat_right]
    exact h.high w

include h in
theorem opposite (w : ℝ) (hw : w ∈ patch u.r) (i : Fin (n+m)) :
    lowerHeat u.r ≤ s.oppositeHeat l w i := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [oppositeHeat,run,full,L,cat_left]
    exact ((h.control j).heat w hw).1
  · rw [oppositeHeat,run,full,L,cat_right]
    exact (half_le_self (exp_pos (-u.r)).le).trans (exp_le_exp.mpr hw.1)

private theorem ratio_bound {z a v r b : ℝ} (hz : z ∈ Icc (lowerHeat r) (upperHeat r))
    (ha : 2 ≤ a) (hv : v ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 2) :
    (b/(1+z)^2)*(z-v)^2/(a*z) ≤ 2*(upperHeat r+1)^2/lowerHeat r := by
  have he : 0 < lowerHeat r := by unfold lowerHeat; positivity
  have hp := he.trans_le hz.1
  have hh : |z-v| ≤ upperHeat r + 1 := by
    exact abs_le.mpr ⟨by linarith only [hv.2,hp,hz.2],by linarith only [hv.1,hz.2]⟩
  have hs : (z-v)^2 ≤ (upperHeat r+1)^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hh 2
  have hl : lowerHeat r ≤ a*z :=
    hz.1.trans (le_mul_of_one_le_left hp.le (one_le_two.trans ha))
  have hr : b/(1+z)^2 ≤ 2 := (div_le_self hb.1
    (one_le_pow₀ (le_add_of_nonneg_right hp.le))).trans hb.2
  exact div_le_div₀ (by positivity) (mul_le_mul hr hs (sq_nonneg _) zero_le_two) he hl

include h in
theorem weight (w : ℝ) (hw : w ∈ patch u.r) (i : Fin n) :
    let j := Fin.castAdd m i
    let z := s.oppositeHeat l w j
    let v := (s.run l j).h w
    (s.run l j).rate w * (z-v)^2 / (s.a i*z) ≤
      2*(upperHeat u.r + 1)^2/lowerHeat u.r := by
  have hz := (h.control i).heat w hw
  have hs := (h.control i).speed w hw
  have hp := lt_of_lt_of_le (by unfold lowerHeat; positivity : 0 < lowerHeat u.r) hz.1
  have ht := (s.ht i).trans (s.htT i)
  have hlo := (Sync.h_pos (s.hp i) ht hp).le
  have hhi := (Sync.h_bound (s.hp i) ht hp).trans
    ((div_le_one (s.hp i)).mpr (h.toFits.axis i).levels.ref)
  dsimp only
  rw [oppositeHeat,run,full,L,cat_left]
  exact ratio_bound hz (h.toFits.floor i) ⟨hlo,hhi⟩ hs

end Cover
end Six.SyncJoin.Setup.Schedule
