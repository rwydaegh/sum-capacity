import Six.HighThreshold
import Six.HighCalibrate

/-! # A common terminal time and an interval for both finite clocks -/

noncomputable section
namespace Six.SyncJoin.Setup

open MeasureTheory ProbabilityTheory Letters Letters.Channel Real Sync SyncComplement Set Filter
open scoped Topology Interval

variable {B R : ℝ} (C : Calibration B R)

structure Scalar (r σ P T t d q : ℝ) : Prop where
  levels : WideClose P T t d q
  below : t < T
  early : d/q < 3/10
  axis : 1/(Sync.p P T t+t) < (exp 1)⁻¹ + C.margin.c₀/4
  ending : 1 + C.margin.ξ < (q+d)*exp (-q/(q+d)+C.margin.lam)
  gain : 1-C.ε/4 < ∫ w in -r..r, pathGain P T (t/Sync.p P T t) (d/q) w
  drift : ∀ z ∈ wideLevels,
    |SyncComplement.drift P T (t/Sync.p P T t) (d/q) z-C.margin.lam*bump (log z)| ≤ σ

structure Schedule where
  T : ℝ
  r : ℝ
  σ : ℝ
  M : ℝ
  δ : ℝ
  hT : 0 < T
  hT' : T < 1
  hr : 4 < r
  hσ : 0 < σ
  absorb : 4*C.base.F*σ^2 ≤ 1
  hM : 0 < M
  hδ : 0 < δ
  fits : ∀ P t d : ℝ, M ≤ P → 0 < t → t < δ → 0 < d → d < δ →
    Scalar C r σ P T t d (exp 1-d)

theorem schedule : Nonempty (Schedule C) := by
  obtain ⟨r,hr,_,hT⟩ := SyncComplement.thresholds (l := regime) (a := C.accuracy) 4
  have he : ∀ᶠ T : ℝ in 𝓝[<] 1, 2 < exp 1*T ∧ exp 1*T < 4 := by
    have hh := (show Tendsto (fun x : ℝ => x) (𝓝 1) (𝓝 1) from tendsto_id).const_mul (exp 1)
    have h := hh.eventually (Ioo_mem_nhds (by simpa using exp_one_gt_two : (2:ℝ) < exp 1*1)
      (by linarith only [exp_one_lt_three] : exp 1*1 < 4))
    exact h.filter_mono nhdsWithin_le_nhds
  obtain ⟨T,⟨ht,ht',hg⟩,hl,hu⟩ := (hT.and he).exists
  obtain ⟨σ,hσ,hσ',hs⟩ := speed_margin (l := regime) C.margin wide_compact wide_pos C.bound
  have hw := wide_eventually power_limit ht hl hu first_limit last_limit last_power_limit (exp_pos 1)
  have hk := hg power_limit power_limit first_limit first_limit last_limit last_power_limit
  have hd := hs power_limit tendsto_const_nhds ht
    (start_tendsto power_limit tendsto_const_nhds ht first_limit) ratio_limit
  have hq := (ratio_limit.mono_right nhdsWithin_le_nhds).eventually
    (gt_mem_nhds (by norm_num : (0:ℝ) < 3/10))
  have ha : ∀ᶠ z in regime, Scalar C r σ z.1 T z.2.1 z.2.2 (exp 1-z.2.2) := by
    filter_upwards [hw,hk,hd,hq] with z h₁ h₂ h₃ h₄
    exact ⟨h₁,h₂.1,h₄,h₂.2.2.1,h₂.2.2.2.2.1,h₂.2.2.2.2.2,h₃⟩
  obtain ⟨M,δ,hM,hδ,hfit⟩ := regime_box
    (f := fun P t d => Scalar C r σ P T t d (exp 1-d)) ha
  exact ⟨T,r,σ,M,δ,ht,ht',hr,hσ,hσ',hM,hδ,hfit⟩

end Six.SyncJoin.Setup
