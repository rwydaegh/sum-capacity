import Six.JoinsRange
import Six.Separate

/-! The contact functions and the neighborhoods are chosen before the
power budget and the two channel signs. -/

noncomputable section

namespace Six.Joins

open Filter Real Set Letters.Operational
open scoped Topology

variable {g δ ε : ℝ}

theorem eventual_stop (ε : ℝ) :
    ∀ᶠ g : ℝ in 𝓝[>] 0, exp 1+ε ≤ g^2 * star g := by
  have hid : Tendsto (fun g : ℝ => g) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have h := (hid.mul_const (exp 1+ε)).eventually_lt star_scaled_limit (by simp)
  filter_upwards [h, self_mem_nhdsWithin] with g h hg
  exact le_of_mul_le_mul_left h.le hg

theorem eventual_width {α h z r s t : Plane → ℝ} {a p b : ℝ → ℝ}
    (C : Curve α h z r s t) (L : LowContact.Family a p b) :
    ∀ᶠ g : ℝ in 𝓝[>] 0, √g ≤ 2 * budget z s t g 1 - b g := by
  have he : 1 < 2*√(exp 1) := by
    have hu : 1 ≤ √(exp 1) :=
      (le_sqrt zero_le_one (exp_pos 1).le).mpr (by linarith [exp_one_gt_two])
    linarith
  filter_upwards [(C.width L).eventually (eventually_gt_nhds he), self_mem_nhdsWithin]
    with g h hg
  have hw := (lt_div_iff₀ (sqrt_pos.mpr hg)).mp h
  linarith only [hw,sqrt_nonneg g]

/-- The window intersects both the middle branch and the range starting
a fixed distance to the right of e. -/
theorem eventual_window (hδ : 0 < δ) (hδ' : δ < 1/100) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ g : ℝ in 𝓝[>] 0, ∃ D : Plan g,
      Window δ ε D ∧ Separate.Uniform D.α D.h D.z D.r g := by
  obtain ⟨a,p,b,L⟩ := LowContact.exists_family
  obtain ⟨z,r,A⟩ := exists_shared
  obtain ⟨s,t,S⟩ := exists_single
  obtain ⟨α,h,C⟩ := curve_of_contacts A S
  obtain ⟨ε,hε,hR⟩ := C.right_edge S hδ
  have hstart := (C.right_limit.eventually
    (eventually_lt_nhds (show exp 1 < exp 1+ε by linarith))).filter_mono
      (nhdsWithin_le_nhds (s := Ioi 0))
  have hg : ∀ᶠ g : ℝ in 𝓝[>] 0, g < 1/10000 :=
    (eventually_lt_nhds (by norm_num : (0:ℝ) < 1/10000)).filter_mono nhdsWithin_le_nhds
  refine ⟨ε,hε,?_⟩
  filter_upwards [eventually_plan_of_family L C, hg, L.eventually_small,
    L.single_limit.eventually (eventually_gt_nhds exp_one_gt_two),
    eventual_width C L, LeftEdge.control A C L hδ, hstart, eventual_stop ε,
    C.middle_edge hδ, hR, Separate.eventual_bounds C]
    with g hplan hs henergy hb hw hleft hstart hstop hmid hright hsep
  obtain ⟨D,h₀,hp,hb₀,hα,hh,hz,hr,hs₀,ht⟩ := hplan
  refine ⟨D, ⟨⟨hs,hδ',?_,?_,?_,?_⟩,?_,hstop,?_,?_⟩,?_⟩
  · rwa [hp]
  · rw [hb₀]
    exact hb.le
  · rwa [Plan.mMinus,hz,hs₀,ht,hb₀]
  · rwa [Plan.mMinus,hz,hs₀,ht,hb₀]
  · rw [Plan.mPlus,hz,hs₀,ht]
    exact hstart.le
  · rwa [hα,hh,hz,hr,hs₀,ht]
  · rwa [Plan.mPlus,hz,hs₀,ht]
  · rwa [hα,hh,hz,hr]

theorem Master.through_fourth (H : Master) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ g : ℝ in 𝓝[>] 0, ∃ D : Plan g,
      D.mPlus ≤ exp 1+ε ∧ exp 1+ε ≤ D.mStar ∧ Separate.Uniform D.α D.h D.z D.r g ∧
      ∀ a b P : ℝ, a^2 = g → b^2 = g → 0 ≤ P → g^2*P ≤ exp 1+ε →
        sumCapacity a b P P = D.rate (g^2*P) := by
  obtain ⟨δ,hd,hd',hh⟩ := H
  obtain ⟨ε,hε,hW⟩ := eventual_window hd hd'
  refine ⟨ε,hε,?_⟩
  filter_upwards [hh,hW] with g h hwin
  obtain ⟨D,C,hsep⟩ := hwin
  exact ⟨D,C.start,C.stop,hsep,fun _ _ _ ha hb hp hm => C.capacity h ha hb hp hm⟩

end Six.Joins

