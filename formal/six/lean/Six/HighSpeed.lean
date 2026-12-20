import Six.HighWide
import Six.HighBand

/-! # The posterior rates on the enlarged interval -/

noncomputable section
namespace Six.SyncJoin.Setup

open MeasureTheory ProbabilityTheory Letters Letters.Channel Real Sync SyncGradient
  SyncSeparation Set Filter
open scoped Topology

variable {n m : ℕ} (s : Setup n m) (lam : ℝ)

theorem WideClose.close {P T t d q : ℝ} (h : WideClose P T t d q) : Close P T t d q := by
  have hh : centralLevels ⊆ wideLevels := Icc_subset_Icc le_rfl (by norm_num)
  exact ⟨h.power,fun v hv => h.heat v (hh hv),fun v hv => h.rate v (hh hv)⟩

theorem wide_low (hc : ∀ i, WideClose (s.P i) s.T (s.t i) s.d s.q)
    (w : ℝ) (hw : w ∈ wide) (i : Fin n) :
    1/100 ≤ (s.run lam (Fin.castAdd m i)).rate w ∧
    (s.run lam (Fin.castAdd m i)).h w ∈ Icc (0:ℝ) 1 ∧
    s.oppositeHeat lam w (Fin.castAdd m i) ∈ Icc (1/4:ℝ) 5 := by
  let P := s.P i
  let A := s.t i / s.a i
  let B := s.d/s.q
  let z := Sync.s P s.T A B (exp w)
  have he := wide_exp hw
  have ht : |z-exp w| ≤ 1/100 := (hc i).heat _ he
  have hv : |Sync.speed P s.T A B (exp w)-1| ≤ 1/100 := (hc i).rate _ he
  have hz : z ∈ Icc (1/4:ℝ) 5 := by
    obtain ⟨hl,hu⟩ := abs_le.mp ht
    exact ⟨by linarith only [hl,(show 3/10 ≤ exp w from he.1)],
      by linarith only [hu,(show exp w ≤ 4 from he.2)]⟩
  have h₀ : 0 < z := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/4) hz.1
  have hT := (s.ht i).trans (s.htT i)
  rw [oppositeHeat,run,full,L,cat_left]
  refine ⟨?_,⟨(Sync.h_pos (s.hp i) hT h₀).le, (Sync.h_bound (s.hp i) hT h₀).trans
    ((div_le_one (s.hp i)).mpr (hc i).ref)⟩,hz⟩
  change 1/100 ≤ Sync.speed P s.T A B (exp w)/(1+z)^2
  rw [le_div_iff₀ (by positivity)]
  have hh := pow_le_pow_left₀ (by positivity : 0 ≤ 1+z)
    (add_le_add le_rfl hz.2) 2
  linarith only [hh,(abs_le.mp hv).1]

theorem wide_speed (hl : 0 ≤ lam)
    (hc : ∀ i, WideClose (s.P i) s.T (s.t i) s.d s.q)
    (w : ℝ) (hw : w ∈ wide) (i : Fin (n+m)) :
    1/100 ≤ (s.run lam i).rate w ∧
    (s.run lam i).h w ∈ Icc (0:ℝ) 1 ∧
    s.oppositeHeat lam w i ∈ Icc (1/4:ℝ) 5 ∧
    1/100 ≤ SyncJoin.speed (s.run lam i) w ∧ 1/100 ≤ s.rates lam w i := by
  have hb : 1/100 ≤ (s.run lam i).rate w ∧
      (s.run lam i).h w ∈ Icc (0:ℝ) 1 ∧ s.oppositeHeat lam w i ∈ Icc (1/4:ℝ) 5 := by
    refine Fin.addCases (fun j => s.wide_low lam hc w hw j) (fun j => ?_) i
    rw [oppositeHeat,run,full,L,cat_right]
    change 1/100 ≤ 1/(1+exp w)^2 ∧ (0:ℝ) ∈ Icc 0 1 ∧ exp w ∈ Icc (1/4:ℝ) 5
    have hh := wide_exp hw
    have hm : exp w ≤ 4 := hh.2
    refine ⟨?_,⟨le_rfl,zero_le_one⟩,⟨(by norm_num : (1:ℝ)/4 ≤ 3/10).trans hh.1,
      hm.trans (by norm_num)⟩⟩
    rw [le_div_iff₀ (by positivity)]
    linarith only [pow_le_pow_left₀ (by positivity : 0 ≤ 1+exp w) (add_le_add le_rfl hm) 2]
  obtain ⟨hr,hh,hs⟩ := hb
  have hg (z : ℝ) (hz : 0 ≤ z) : 1/100 ≤ (s.run lam i).rate w * (1+z)^2 :=
    hr.trans (le_mul_of_one_le_right ((by norm_num : (0:ℝ) ≤ 1/100).trans hr)
      (one_le_pow₀ (le_add_of_nonneg_right hz)))
  exact ⟨hr,hh,hs,(hg _ hh.1).trans (le_add_of_nonneg_right (s.acc_nn lam hl i w)),
    hg _ ((by norm_num : (0:ℝ) ≤ 1/4).trans hs.1)⟩

end Six.SyncJoin.Setup
