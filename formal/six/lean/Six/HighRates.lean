import Six.HighSchedule
import Six.SyncJoinPosterior

/-! # The bound on the difference of the two speeds in the posterior calculation -/

noncomputable section
namespace Six.SyncJoin.Setup.Schedule.Fits

open Real Sync SyncComplement SyncSeparation SyncGradient

variable {B R : ℝ} {C : Calibration B R} {u : Schedule C}
  {n m : ℕ} {s : Setup n m} (h : u.Fits s)

local notation "l" => C.margin.lam

private theorem rate_product {P T a b v : ℝ} (hp : 0 < Sync.s P T a b v) :
    Sync.rate P T a b v * (1+Sync.s P T a b v)^2 = Sync.speed P T a b v := by
  exact div_mul_cancel₀ _ (by positivity : (1+Sync.s P T a b v)^2 ≠ 0)

include h in
theorem speeds (w : ℝ) (hw : w ∈ wide) : s.Speeds l w u.σ := by
  have hh := h.wide_rates w hw
  refine ⟨fun i => (hh i).1,fun i => (hh i).2.1,fun i => (hh i).2.2.1,
    fun i => (hh i).2.2.2.1,fun i => (hh i).2.2.2.2,?_⟩
  intro i hi
  obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hi
  change |SyncJoin.speed (s.run l (Fin.castAdd m j)) w +
    s.rates l w (Fin.castAdd m j) - referenceRate l w| ≤ u.σ
  have hp : 0 < s.oppositeHeat l w (Fin.castAdd m j) :=
    lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/4) (hh _).2.2.1.1
  rw [oppositeHeat,run,full,L,cat_left] at hp
  rw [SyncJoin.speed,rates,run,full,L,cat_left]
  let P := s.P j
  let a := s.t j/s.a j
  let b := s.d/s.q
  let z := Sync.s P s.T a b (exp w)
  change |Sync.rate P s.T a b (exp w)*(1+Sync.h P s.T z)^2 + 0 +
    Sync.rate P s.T a b (exp w)*(1+z)^2 - referenceRate l w| ≤ u.σ
  have hz : 0 < Sync.s P s.T a b (exp w) := hp
  rw [show Sync.rate P s.T a b (exp w)*(1+z)^2 = _ from rate_product hz]
  have he := h.mismatch j w hw
  unfold SyncComplement.drift at he
  unfold referenceRate
  rw [show 1/(1+exp w)^2+l*bump w+1 = (1/(1+exp w)^2+1)+l*bump w by ring,
    ← sub_sub,add_zero]
  exact he

end Six.SyncJoin.Setup.Schedule.Fits
