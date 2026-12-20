import Six.Sum

/-! # The transition points in the capacity theorem

The functions of the gain used in the asymptotic formulas must be
the same ones that give the capacity for each fixed gain. -/

noncomputable section
namespace Six

open Filter Real Set Letters.Operational
open scoped Topology Asymptotics

structure Transitions where
  L : ℝ → ℝ
  S : ℝ → ℝ
  left : ℝ → ℝ
  right : ℝ → ℝ
  low : (fun g => L g - √(exp 1)*√g) =O[𝓝[>] 0] fun g => g
  start : (fun g => S g - (exp 1/2 - 2*√(exp 1)*√g)) =O[𝓝[>] 0] fun g => g
  stop : (fun g => left g - exp 1/2) =O[𝓝[>] 0] fun g => g
  endPoint : (fun g => right g - exp 1) =O[𝓝[>] 0] fun g => g
  width : Tendsto (fun g => (left g - S g) / √g) (𝓝[>] 0) (𝓝 (2*√(exp 1)))

def Transitions.agree (T : Transitions) {g : ℝ} (D : Plan g) : Prop :=
  D.mL = T.L g ∧ D.mS = T.S g ∧ D.mMinus = T.left g ∧ D.mPlus = T.right g

namespace Joins

theorem Master.uniform (H : Master) :
    ∃ T : Transitions, ∀ᶠ g : ℝ in 𝓝[>] 0, ∃ D : Plan g,
      T.agree D ∧ Separate.Uniform D.α D.h D.z D.r g ∧
      ∀ a b P : ℝ, a^2 = g → b^2 = g → 0 ≤ P →
        sumCapacity a b P P = D.rate (g^2*P) := by
  obtain ⟨δ,hδ,hδ',hcomp⟩ := H
  obtain ⟨a,p,b,L⟩ := LowContact.exists_family
  obtain ⟨z,r,A⟩ := exists_shared
  obtain ⟨s,t,S⟩ := exists_single
  obtain ⟨α,h,C⟩ := curve_of_contacts A S
  let W : Plane → Params := fun u => (u.1, α u, h u)
  refine ⟨⟨fun g => g*p g, fun g => b g/2, fun g => budget (z ∘ W) (s ∘ W) (t ∘ W) g 1,
    fun g => budget (z ∘ W) (s ∘ W) (t ∘ W) g 0, L.private_error, L.single_error,
    C.left_error, C.right_error, C.width L⟩,?_⟩
  obtain ⟨ε,hε,hR⟩ := C.right_edge S hδ
  have hstart := (C.right_limit.eventually
    (eventually_lt_nhds (show exp 1 < exp 1+ε by linarith))).filter_mono
      (nhdsWithin_le_nhds (s := Ioi 0))
  have hg : ∀ᶠ g : ℝ in 𝓝[>] 0, g < 1/10000 :=
    (eventually_lt_nhds (by norm_num : (0:ℝ) < 1/10000)).filter_mono nhdsWithin_le_nhds
  filter_upwards [eventually_plan_of_family L C, hg, L.eventually_small,
    L.single_limit.eventually (eventually_gt_nhds exp_one_gt_two),
    eventual_width C L, LeftEdge.control A C L hδ, hstart, eventual_stop ε,
    C.middle_edge hδ, hR, Separate.eventual_bounds C, hcomp, Euler.high ε hε]
    with g hplan hs henergy hb hw hleft hstart hstop hmid hright hsep hc hhigh
  obtain ⟨D,h₀,hp,hb₀,hα,hh,hz,hr,hs₀,ht⟩ := hplan
  have hw' : Window δ ε D := by
    refine ⟨⟨hs,hδ',?_,?_,?_,?_⟩,?_,hstop,?_,?_⟩
    · rwa [hp]
    · rw [hb₀]
      exact hb.le
    · rwa [Plan.mMinus,hz,hs₀,ht,hb₀]
    · rwa [Plan.mMinus,hz,hs₀,ht,hb₀]
    · rw [Plan.mPlus,hz,hs₀,ht]
      exact hstart.le
    · rwa [hα,hh,hz,hr,hs₀,ht]
    · rwa [Plan.mPlus,hz,hs₀,ht]
  refine ⟨D,?_,?_,?_⟩
  · simp only [Transitions.agree, Plan.mL, Plan.mS, Plan.mMinus, Plan.mPlus,
      hp,hb₀,hz,hs₀,ht,W,Function.comp_def,and_self]
  · rwa [hα,hh,hz,hr]
  intro a₁ a₂ P ha₁ ha₂ hP
  rcases le_total (g^2*P) (exp 1+ε) with h₁|h₂
  · exact hw'.capacity hc ha₁ ha₂ hP h₁
  exact D.high_capacity ha₁ ha₂ hP (hw'.start.trans h₂) (hhigh ha₁ ha₂ hP h₂)

end Joins
end Six
