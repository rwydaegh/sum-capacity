import Six.SyncJoinBounds
import Six.SyncLimits

/-! # One set of clock bounds for every dimension -/

noncomputable section
namespace Six.SyncJoin.Setup

open MeasureTheory ProbabilityTheory Letters Letters.Channel Real Sync SyncGradient
  SyncSeparation Finset Set
open scoped Topology

def fixedBand : Band where
  σ := 1/4
  S := 4
  ratio := 6/5
  ε := 1/20
  speed := 99/100
  ρ := 3/5
  M := 256
  ρ₀ := 1/512
  P := 4
  hσ := by norm_num
  hσ1 := by norm_num
  hS := by norm_num
  hr := by norm_num
  he := by norm_num
  he1 := by norm_num
  hv := by norm_num
  hv2 := by norm_num
  hρ := by norm_num
  hρ₀ := by norm_num
  hP := by norm_num
  gap := by norm_num

def centralLevels := Icc (3/10 : ℝ) (19/5)

theorem central_exp {w : ℝ} (hw : w ∈ J) : exp w ∈ centralLevels := by
  constructor
  · have h := exp_le_exp.mpr hw.1
    rwa [exp_log (by norm_num : (0:ℝ) < 3/10)] at h
  · have h := exp_le_exp.mpr hw.2
    rwa [exp_log (by norm_num : (0:ℝ) < 19/5)] at h

structure Close (P T t d q : ℝ) : Prop where
  power : 2 ≤ Sync.p P T t ∧ Sync.p P T t ≤ 4
  heat : ∀ v ∈ centralLevels, |Sync.s P T (t/Sync.p P T t) (d/q) v - v| ≤ 1/100
  rate : ∀ v ∈ centralLevels, |Sync.speed P T (t/Sync.p P T t) (d/q) v - 1| ≤ 1/100

variable {n m : ℕ} (s : Setup n m) (lam : ℝ)

theorem low_clock (i : Fin n) (w : ℝ) :
    s.oppositeHeat lam w (Fin.castAdd m i) =
      Sync.s (s.P i) s.T (s.t i / s.a i) (s.d/s.q) (exp w) := by
  rw [oppositeHeat,run,full,L,cat_left]
  rfl

theorem low_speed (h : s.early) (i : Fin n) {w : ℝ} (hw : w ∈ J) :
    s.rates lam w (Fin.castAdd m i) =
      Sync.speed (s.P i) s.T (s.t i / s.a i) (s.d/s.q) (exp w) := by
  have hh := s.heat_pos lam h w hw (Fin.castAdd m i)
  rw [low_clock] at hh
  rw [rates,run,full,L,cat_left]
  exact div_mul_cancel₀ _ (pow_ne_zero 2 (add_pos one_pos hh).ne')

theorem near_clock (h : s.early)
    (hc : ∀ i, Close (s.P i) s.T (s.t i) s.d s.q)
    {w : ℝ} (hw : w ∈ J) (i : Fin (n+m)) :
    |s.oppositeHeat lam w i - exp w| ≤ 1/100 ∧ |s.rates lam w i - 1| ≤ 1/100 := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [low_clock,low_speed s lam h _ hw]
    exact ⟨(hc j).heat _ (central_exp hw),(hc j).rate _ (central_exp hw)⟩
  · rw [oppositeHeat,rates,run,full,L,cat_right]
    change |exp w-exp w| ≤ 1/100 ∧ |1/(1+exp w)^2 * (1+exp w)^2 - 1| ≤ 1/100
    rw [div_mul_cancel₀ _ (by positivity)]
    norm_num

end Six.SyncJoin.Setup
