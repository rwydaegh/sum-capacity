import Six.HighCalibrate
import Six.FrameParameters

/-! # The two smoothing parameters and the last power threshold -/

noncomputable section
namespace Six.SyncJoin.Setup

open Real SyncComplement FrameParameters

variable {b : Base} {p : Margin b} {ε : ℝ} (a : Accuracy p ε)
    (A M σ V : ℝ)

structure Prices where
  δ : ℝ
  β : ℝ
  N : ℝ
  hδ : 0 < δ
  hβ : 1 ≤ β
  noisy : 2*(M/σ) ≤ β
  budget : M+M/σ+1 ≤ β
  cheap : a.K+7*(M/σ) ≤ δ*√β
  small : A*δ*V ≤ a.δ'^2/2
  central : 200*δ+2000*M/β ≤ a.δ/6
  hN : 0 < N
  reference : ∀ G P : ℝ, 0 ≤ G → G ≤ 1 → N ≤ P →
    (1-a.δ')*(G/P)*(3*(M/σ)) ≤ a.δ'/2

theorem prices (_hA : 0 ≤ A) (hM : 0 < M) (hσ : 0 < σ) (_hV : 0 ≤ V) :
    Nonempty (Prices a A M σ V) := by
  have hd := a.hδ
  have hd' := a.hδ'
  have hu := div_pos hM hσ
  obtain ⟨δ,hδ,hl,hr⟩ := FrameParameters.small_mul (A*V)
    (show (0:ℝ) < a.δ/2400 by positivity) (show (0:ℝ) < a.δ'^2/2 by positivity)
  let β := max 1 (max (2*(M/σ)) (max (M+M/σ+1)
    (max (((a.K+7*(M/σ))/δ)^2) (2000*M/(a.δ/12)))))
  have hb : 1 ≤ β := le_max_left _ _
  have hx : 0 < β := one_pos.trans_le hb
  have ht : 2*(M/σ) ≤ β := (le_max_left _ _).trans (le_max_right _ _)
  have hy : max (M+M/σ+1) (max (((a.K+7*(M/σ))/δ)^2) (2000*M/(a.δ/12))) ≤ β :=
    (le_max_right _ _).trans (le_max_right _ _)
  let N := 3*(M/σ)/(a.δ'/2)
  have hn : 0 < N := by unfold N; positivity
  refine ⟨⟨δ,β,N,hδ,hb,ht,(le_max_left _ _).trans hy,?_,?_,?_,hn,?_⟩⟩
  · have hs : ((a.K+7*(M/σ))/δ)^2 ≤ β :=
      (le_max_left _ _).trans ((le_max_right _ _).trans hy)
    rw [mul_comm δ,← div_le_iff₀ hδ]
    exact (le_abs_self _).trans (by rw [← sqrt_sq_eq_abs]; exact sqrt_le_sqrt hs)
  · linarith only [hr]
  · have hs : 2000*M/(a.δ/12) ≤ β := (le_max_right _ _).trans ((le_max_right _ _).trans hy)
    have hq : 2000*M/β ≤ a.δ/12 := (div_le_iff₀ hx).mpr
      (by rw [mul_comm (a.δ/12)]; exact (div_le_iff₀ (by positivity : 0 < a.δ/12)).mp hs)
    linarith only [hl,hq]
  · intro G P hg hg' hp
    have hP := hn.trans_le hp
    have hq : (1-a.δ')*(G/P) ≤ 1/P := by
      exact (mul_le_of_le_one_left (div_nonneg hg hP.le)
        (sub_le_self _ hd'.le)).trans (div_le_div_of_nonneg_right hg' hP.le)
    refine (mul_le_mul_of_nonneg_right hq (by positivity : 0 ≤ 3*(M/σ))).trans ?_
    rw [one_div,inv_mul_eq_div,div_le_iff₀ hP,mul_comm (a.δ'/2)]
    exact (div_le_iff₀ (by positivity : 0 < a.δ'/2)).mp hp

end Six.SyncJoin.Setup
