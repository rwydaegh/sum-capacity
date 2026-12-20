import Six.LowShift
import Six.HotJoin

/-!
# A change of side observation at heat one

First produce the old observation from the pilot reading and independent
randomness. Change the signal in its second component, then add fresh
Gaussian noise. The squared change pays for the increase in information.
-/

noncomputable section
namespace Six.TerminalRows

open Letters.Channel GaussianInputs FrameLabel FramePilotRef Comparison Frames
  MeasureTheory ProbabilityTheory InformationTheory CostLow FrameClean LowShift
open scoped ENNReal ProbabilityTheory

variable {l m n : ℕ} {A Ω Ξ : Type} [MeasurableSpace A] [MeasurableSpace Ω]
  [MeasurableSpace Ξ] {S : Measure (A × Space m)} [IsProbabilityMeasure S]
  (μ : Measure Ω) [IsProbabilityMeasure μ] (ν : Measure Ξ) [IsProbabilityMeasure ν]
  {Z : Ω → Space l} {X Y : Ω → Space n} {U : Ω → Space m}
  {g : A × Ξ → Space l × Space n} {v : Reference} {k : Constants}
  {b : Heats} {f : Frame} {i j : Row} {u t K : ℝ}

theorem Budget.shift (h : Budget v k b f i j u S)
    (hz : Measurable Z) (hx : Measurable X) (hy : Measurable Y)
    (hu : Measurable U) (hg : Measurable g)
    (hi : Integrable (fun ω => ‖Z ω‖^2) μ)
    (hc : Integrable (fun ω => ‖Y ω - X ω‖^2) μ)
    (hs : μ.map (fun ω => ((Z ω,X ω),U ω)) = simulate S ν g)
    (ht : 0 < t) (hK : 0 ≤ K)
    (hfit : K+(b.D-1)/(1-(k.θ+u))+(1+v.g*v.r)*k.res ≤ k.low)
    (hcost : (∫ ω, ‖Y ω - X ω‖^2 ∂μ) ≤ t*K*v.g*(residual v i j+k.θ*f.B))
    (V : ℝ) :
    Nonempty (Joined (μ.prod (normal n t)) (fun z => (Z z.1,Y z.1 + z.2))
      (U ∘ Prod.fst) V (1+v.p) (allowance v k f i j)) := by
  refine h (μ := μ.prod (normal n t)) (l := l) (W := Space n)
    (X := fun z => (Z z.1,Y z.1 + z.2)) (U := U ∘ Prod.fst)
    ((hz.comp measurable_fst).prodMk ((hy.comp measurable_fst).add measurable_snd))
    (hu.comp measurable_fst) (hi.comp_fst (normal n t)) V K hK hfit ?_ ?_
  · have hh := congrArg Measure.snd hs
    rw [Measure.snd_map_prodMk (hz.prodMk hx) hu, sim_snd S ν g hg] at hh
    rw [← Measure.map_map hu measurable_fst, ← Measure.fst, Measure.fst_prod, hh]
  · have hh := LowShift.bound μ hz hx hy hu ht hc
    rw [hs] at hh
    refine hh.trans (add_le_add (data_processing S ν g hg) (ENNReal.ofReal_le_ofReal ?_))
    rw [div_le_iff₀ (by positivity : 0 < 2*t)]
    exact hcost.trans_eq (by ring)

end Six.TerminalRows
