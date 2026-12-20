import Six.LowChange

/-! # Use the same joint observation on the original experiment -/

noncomputable section
namespace Six.TerminalRows

open Letters.Channel GaussianInputs FrameLabel FramePilotRef Comparison Frames
  MeasureTheory ProbabilityTheory InformationTheory CostLow FrameClean LowShift
open scoped ENNReal ProbabilityTheory

variable {l m n : ℕ} {A Ω Ξ Γ : Type} [MeasurableSpace A] [MeasurableSpace Ω]
  [MeasurableSpace Ξ] [MeasurableSpace Γ] {S : Measure (A × Space m)} [IsProbabilityMeasure S]
  (μ : Measure Ω) [IsProbabilityMeasure μ] (ν : Measure Ξ) [IsProbabilityMeasure ν]
  {Z : Ω → Space l} {X Y : Ω → Space n} {U : Ω → Space m}
  {g : A × Ξ → Space l × Space n} {v : Reference} {k : Constants}
  {b : Heats} {f : Frame} {i j : Row} {u t K : ℝ}
  {ρ : Measure Γ} [IsProbabilityMeasure ρ] {L : Γ → Space l × Space n} {R : Γ → Space m}

theorem Budget.transfer (h : Budget v k b f i j u S)
    (hz : Measurable Z) (hx : Measurable X) (hy : Measurable Y)
    (hu : Measurable U) (hg : Measurable g)
    (hi : Integrable (fun ω => ‖Z ω‖^2) μ)
    (hc : Integrable (fun ω => ‖Y ω - X ω‖^2) μ)
    (hs : μ.map (fun ω => ((Z ω,X ω),U ω)) = simulate S ν g)
    (ht : 0 < t) (hK : 0 ≤ K)
    (hfit : K+(b.D-1)/(1-(k.θ+u))+(1+v.g*v.r)*k.res ≤ k.low)
    (hcost : (∫ ω, ‖Y ω - X ω‖^2 ∂μ) ≤ t*K*v.g*(residual v i j+k.θ*f.B))
    (hl : Measurable L) (hr : Measurable R)
    (he : ρ.map (fun ω => (L ω,R ω)) = LowShift.read μ Z Y U t)
    (V : ℝ) :
    Nonempty (Joined ρ L R V (1+v.p) (allowance v k f i j)) := by
  have hd : Measurable (fun z : Ω × Space n => (Z z.1, Y z.1 + z.2)) :=
    (hz.comp measurable_fst).prodMk ((hy.comp measurable_fst).add measurable_snd)
  have hud : Measurable (fun z : Ω × Space n => U z.1) := hu.comp measurable_fst
  have hm := hd.prodMk hud
  have hw : Integrable (fun z => ‖z.1.1‖^2) (LowShift.read μ Z Y U t) := by
    unfold LowShift.read
    rw [integrable_map_measure (by fun_prop) hm.aemeasurable]
    exact hi.comp_fst _
  rw [← he,integrable_map_measure (by fun_prop) (hl.prodMk hr).aemeasurable] at hw
  refine h hl hr hw V K hK hfit ?_ ?_
  · have hh := congrArg Measure.snd hs
    rw [Measure.snd_map_prodMk (hz.prodMk hx) hu, sim_snd S ν g hg] at hh
    rw [← Measure.snd_map_prodMk hl hr,he,LowShift.read,
      Measure.snd_map_prodMk hd hud]
    erw [← Measure.map_map hu measurable_fst, ← Measure.fst, Measure.fst_prod, hh]
  · have hh := LowShift.bound μ hz hx hy hu ht hc
    rw [he]
    rw [hs] at hh
    refine hh.trans (add_le_add (data_processing S ν g hg) (ENNReal.ofReal_le_ofReal ?_))
    rw [div_le_iff₀ (by positivity : 0 < 2*t)]
    exact hcost.trans_eq (by ring)

end Six.TerminalRows
