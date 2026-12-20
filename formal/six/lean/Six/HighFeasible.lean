import Six.HighExtend
import Six.HighPower

/-! # A common gain threshold for the output and entropy estimates -/

noncomputable section
namespace Six.SyncJoin.Setup.Schedule

open Real Comparison Comparison.TwoRows FrameParameters Filter
open scoped Topology

variable {B R : ℝ} {C : Calibration B R} (u : Schedule C) (q : u.Price)
  (a : Choice (u.data q)) (v : Reference)

structure Ready : Prop where
  limit : MeanDegrade.Limits a.k v a.b u.M (min u.δ u.T) C.margin
  coarse : 5*v.g ≤ a.b.η₀
  small : 6*√v.g ≤ a.k.θ
  pilot : a.k.θ ≤ 1/2
  narrow : v.g*v.r ≤ a.b.ξ/8
  scale : 8*a.r ≤ a.b.η₀
  residual : 96/a.r*a.δ ≤ a.k.res
  late : 1 ≤ a.m.late
  output : OutputError.constant a.k.θ u.T a.k.γ a.b.ξ a.k.res ≤ a.k.fine

theorem ready :
    ∀ᶠ g : ℝ in 𝓝[>] 0, ∀ {v : Reference} {δ : ℝ}, Valid v δ → v.β ≤ v.α →
      v.α ≤ 10 → v.g = g → u.Ready q a v := by
  have he : 0 < a.b.η₀/5 := div_pos a.b.η_pos (by norm_num)
  filter_upwards [MeanDegrade.limits a.k a.b u.hM (lt_min u.hδ u.hT) C.margin,
    OutputError.eventually_ready a,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds he)]
    with g hl hw hg
  intro v δ hv hβα hα heq
  obtain ⟨hs,hn⟩ := hw v heq δ hv
  have hη : η a.k ≤ 1/100 := min_le_left _ _
  have hr : a.r < a.b.η₀/8 := a.rmax
  have hh : 96/a.r ≤ a.m.warm := by
    rw [show (96:ℝ) = 32*3 by norm_num]
    exact a.shared
  refine ⟨hl hv hβα hα heq,?_,hs,?_,hn,?_,?_,a.late,?_⟩
  · have h' : g < a.b.η₀/5 := hg
    linarith only [h',heq]
  · linarith only [a.absorb,hη,a.k.res_nonneg,a.k.ν_nonneg]
  · linarith only [hr]
  · exact (mul_le_mul_of_nonneg_right hh a.hδ.le).trans a.decay
  · exact OutputError.scheduled a (fun _ _ _ _ _ _ => le_rfl)

end Six.SyncJoin.Setup.Schedule
