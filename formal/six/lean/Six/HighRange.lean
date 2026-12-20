import Six.HighBand

/-! # The uniform estimates for the three noise levels -/

noncomputable section
namespace Six.SyncJoin.Setup

open MeasureTheory ProbabilityTheory Letters Letters.Channel Real Sync SyncGradient
  SyncSeparation Set Filter
open scoped Topology

variable {n m : ℕ} (s : Setup n m) (lam : ℝ)

theorem in_range (h : s.early)
    (hc : ∀ i, Close (s.P i) s.T (s.t i) s.d s.q)
    (hb : ∀ w ∈ J, lam*bump w ≤ 1/10) :
    s.Range lam fixedBand := by
  refine ⟨h,fun i => ⟨one_le_two.trans (hc i).power.1,(hc i).power.2⟩,
    ?_,?_,?_,?_,?_,hb⟩
  · intro w hw j
    change 1/4 ≤ _
    linarith only [(abs_le.mp (s.near_clock lam h hc hw j).1).1,
      (show 3/10 ≤ exp w from (central_exp hw).1)]
  · intro w hw j
    change _ ≤ 4
    linarith only [(abs_le.mp (s.near_clock lam h hc hw j).1).2,
      (show exp w ≤ 19/5 from (central_exp hw).2)]
  · intro w hw i _ j _
    apply (div_le_iff₀ (s.heat_pos lam h w hw j)).mpr
    change _ ≤ 6/5 * _
    linarith only [(abs_le.mp (s.near_clock lam h hc hw i).1).2,
      (abs_le.mp (s.near_clock lam h hc hw j).1).1,
      (show 3/10 ≤ exp w from (central_exp hw).1)]
  · intro w hw i
    change 99/100 ≤ _
    linarith only [(abs_le.mp (s.near_clock lam h hc hw i).2).1]
  · intro w hw i
    change 2*(99/100)-s.rates lam w i ∈ Icc (1-1/20) (1+1/20)
    obtain ⟨hu,hv⟩ := abs_le.mp (s.near_clock lam h hc hw i).2
    exact ⟨by linarith only [hv],by linarith only [hu]⟩

theorem central_compact : IsCompact centralLevels := isCompact_Icc

theorem central_pos : centralLevels ⊆ Ioi 0 :=
  fun _ h => lt_of_lt_of_le (by norm_num : (0:ℝ) < 3/10) h.1

variable {ι : Type*} {l : Filter ι} {P T t d q : ι → ℝ} {T₀ q₀ : ℝ}

theorem close_eventually (hP : Tendsto P l atTop) (hT : Tendsto T l (𝓝 T₀))
    (hT₀ : 0 < T₀) (hlo : 2 < exp 1*T₀) (hhi : exp 1*T₀ < 4)
    (ht : Tendsto t l (𝓝[>] 0)) (hd : Tendsto d l (𝓝[>] 0))
    (hq : Tendsto q l (𝓝 q₀)) (hq₀ : 0 < q₀) :
    ∀ᶠ i in l, Close (P i) (T i) (t i) (d i) (q i) := by
  have hh := p_tendsto hP hT hT₀ ht
  obtain ⟨hs,hv,_⟩ := path_limits central_compact central_pos hP hT hT₀ ht hd hq hq₀
  have ha := Metric.tendstoUniformlyOn_iff.mp hs (1/100) (by norm_num)
  have hb := Metric.tendstoUniformlyOn_iff.mp hv (1/100) (by norm_num)
  filter_upwards [hh.eventually (Ioo_mem_nhds hlo hhi),ha,hb] with i hi hu hw
  refine ⟨⟨hi.1.le,hi.2.le⟩,?_,?_⟩
  · intro v h
    simpa only [Real.dist_eq,id_eq,abs_sub_comm] using (hu v h).le
  · intro v h
    simpa only [Real.dist_eq,abs_sub_comm] using (hw v h).le

end Six.SyncJoin.Setup
