import Six.HighCover
import Six.HighGain

/-! # The common low reference, including the case of no common coordinates -/

noncomputable section
namespace Six.SyncJoin.Setup.Schedule

open Real Sync Set Filter SyncComplement MeasureTheory
open scoped Interval

variable {B R : ℝ} {C : Calibration B R} (u : Schedule C)
  {n m : ℕ} (s : Setup n m) (S : Finset (Fin (n+m))) (P t : ℝ)

structure Target : Prop where
  cover : u.Cover s
  power : u.M ≤ P
  pos : 0 < t
  small : t < u.δ
  low : S ⊆ lows n m
  same : ∀ i : Fin n, Fin.castAdd m i ∈ S → s.P i = P ∧ s.t i = t

def gain := pathGain P s.T (t/Sync.p P s.T t) (s.d/s.q)

namespace Target
variable {u s S P t} (h : u.Target s S P t)

include h in
theorem test : Scalar C u.r u.σ P s.T t s.d s.q := by
  have ha := h.cover.toFits
  have ht := u.fits P t s.d h.power h.pos h.small s.hd ha.last
  rwa [← ha.total,add_sub_cancel_right,← ha.time] at ht

include h in
theorem integrated :
    IntegrableOn (gain s P t) (patch u.r) ∧
    1-C.ε/4 ≤ ∫ w in patch u.r, gain s P t w ∧
    (∫ w in patch u.r, gain s P t w) ≤ 1 := by
  have ht := h.pos.trans h.test.below
  have hp := u.hM.trans_le h.power
  have hv := div_pos h.pos (p_pos hp h.pos h.test.below)
  have hr : 0 ≤ u.r := (by norm_num : (0:ℝ) ≤ 4).trans u.hr.le
  have hb := div_pos s.hd (s.hd.trans_le s.hdq)
  obtain ⟨h₁,h₂⟩ := integral_window hp ht (h.cover.time.trans_le u.hT'.le) hv hb hr
    h.cover.start_ratio
  refine ⟨h₁,?_,h₂⟩
  rw [patch,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (neg_le_self hr)]
  exact h.test.gain.le

include h in
theorem selected (w : ℝ) (hw : w ∈ patch u.r) :
    ∃ k : ℝ, 0 < k ∧ k ≤ 1 ∧ 0 ≤ gain s P t w ∧
      (∀ i ∈ S, s.directHeat C.margin.lam w i = k) ∧
      (∀ i ∈ S, (s.run C.margin.lam i).h w = s.directHeat C.margin.lam w i / P) ∧
      (∀ i ∈ S, (s.run C.margin.lam i).rate w * s.directHeat C.margin.lam w i =
        gain s P t w) := by
  let a := t/Sync.p P s.T t
  let b := s.d/s.q
  let z := Sync.s P s.T a b (exp w)
  let k := P*Sync.h P s.T z
  have hp := u.hM.trans_le h.power
  have ht := h.pos.trans h.test.below
  have ha : 0 < a := div_pos h.pos (p_pos hp h.pos h.test.below)
  have hb : 0 < b := div_pos s.hd (s.hd.trans_le s.hdq)
  have hv : b ≤ exp w := h.cover.start_ratio.le.trans (exp_le_exp.mpr hw.1)
  have hz : 0 < z := Sync.s_pos hp ht ha hb hv
  obtain ⟨hk,hk'⟩ := finite_heat hp ht (h.cover.time.trans_le u.hT'.le) hz
  have same (i) (hi : i ∈ S) :
      s.directHeat C.margin.lam w i = k ∧
      (s.run C.margin.lam i).h w = Sync.h P s.T z ∧
      (s.run C.margin.lam i).rate w = Sync.rate P s.T a b (exp w) := by
    obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp (h.low hi)
    obtain ⟨hP,ht'⟩ := h.same j hi
    change s.directHeat C.margin.lam w (Fin.castAdd m j) = k ∧
      (s.run C.margin.lam (Fin.castAdd m j)).h w = _ ∧
      (s.run C.margin.lam (Fin.castAdd m j)).rate w = _
    rw [directHeat,run,full,L,cat_left]
    change s.P j * Sync.h (s.P j) s.T
      (Sync.s (s.P j) s.T (s.t j/Sync.p (s.P j) s.T (s.t j)) b (exp w)) = k ∧
      Sync.h (s.P j) s.T (Sync.s (s.P j) s.T (s.t j/Sync.p (s.P j) s.T (s.t j)) b (exp w)) =
        Sync.h P s.T z ∧
      Sync.rate (s.P j) s.T (s.t j/Sync.p (s.P j) s.T (s.t j)) b (exp w) = _
    rw [hP,ht']
    exact ⟨rfl,rfl,rfl⟩
  refine ⟨k,hk,hk',mul_nonneg (Sync.rate_pos hp ht ha hb hv).le hk.le,
    fun i hi => (same i hi).1,?_,?_⟩
  · intro i hi
    rw [(same i hi).1,(same i hi).2.1]
    exact (mul_div_cancel_left₀ _ hp.ne').symm
  · intro i hi
    rw [(same i hi).1,(same i hi).2.2]
    rfl

end Target
end Six.SyncJoin.Setup.Schedule
