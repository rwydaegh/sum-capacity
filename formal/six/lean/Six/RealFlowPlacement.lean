import Six.RealFlowReading
import Six.EntranceRealPlacedRegression

/-! The residual conditions follow from a placement of the conditional
draw inside the observed receiver, a count of the active coordinates,
and the physical residual power. -/

noncomputable section
namespace Six.EntranceReal.RealFlow

open MeasureTheory ProbabilityTheory Finset Comparison Comparison.TwoRows Letters.Channel

variable {ι J A κ Ω Ω' Ξ E : Type} [Fintype ι] [Fintype J] [MeasurableSpace A]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] {n : ℕ}
    [Fintype κ] [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace Ξ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ρ : Measure Ω'} [IsProbabilityMeasure ρ]
    {a : Classes ι J (Space n) A} {k : Constants} {v : Reference} (f : Frame)
    (i j : Row) {b : Heats} {row : κ → Option Bool} {e : OrthonormalBasis κ ℝ E}
    {β₀ S₀ : κ → ℝ} {x : Input E μ} {y : Input E ρ}
    (m : Smoothing k b) {δ : ℝ} (hv : Valid v δ) (hg : 5*v.g ≤ b.η₀)
    (hn : ∀ l, ((univ.filter (fun r => a.row r = l)).card : ℝ) = length f j l)
    (hz : ∀ l, a.inputPower l = noiseExcess v i j l + length f j l * offset v l)

include m hv hg hn hz in
set_option maxHeartbeats 850000 in
theorem residual_of_placement {u : ℝ} (hu : u ∈ Set.Icc b.ell 1)
    (h : Classes.Placement a k v b u row e μ (extend row S₀ (variance k v b u))
      (x.centers row e k v b β₀ u) x.Q) :
    Residual a k v f i j b row e β₀ S₀ x u h.F h.Z := by
  have hs := a.pos k v b m hv hg hu
  refine ⟨h.regression (x.measurable row e k v b β₀ u) hs,h.centered,?_,?_,h.projected⟩
  · exact fun l => (h.response hs l).trans (hn l)
  · intro l
    rw [h.second hs l,hz l,hn l,← target_eq k v b u l]
    ring

set_option maxHeartbeats 1200000 in
/-- At each time the physical coupling and a conditional draw determine
all the fields of the entropy reading. -/
def placedExperiment
    (ν : ℝ → Measure Ξ) (p : ℝ → Ξ → Ω × E) (q : ℝ → Ξ → Ω' × E)
    (hp : ∀ u, HasLaw (p u) (μ.prod (stdGaussian E)) (ν u))
    (hq : ∀ u, HasLaw (q u) (ρ.prod (stdGaussian E)) (ν u))
    (hkeep : ∀ r, row r = none → 0 < S₀ r)
    (hx : x.Power row e k v f j) (hy : y.Power row e k v f j)
    (h : ∀ u ∈ Set.Icc b.ell 1, Classes.Placement a k v b u row e μ
      (extend row S₀ (variance k v b u)) (x.centers row e k v b β₀ u) x.Q)
    (ht : ∀ u ∈ Set.Icc b.ell (1-b.η₀), Transport row e (p u) (q u) (ν u)
      (x.centers row e k v b β₀ u) (y.centers row e k v b β₀ u) y.Q
      (extend row S₀ (variance k v b u)) (extend row S₀ (target k v b u))
      (target k v b u) (fun l => noiseExcess v i j l + length f j l * target k v b u l)
      (a.divergence k v b u)) :
    Experiment a k v f i j b row e β₀ S₀ x y Ξ := by
  classical
  have h₁ : 1 ∈ Set.Icc b.ell 1 := ⟨by unfold Heats.ell; linarith only [b.η_pos],le_rfl⟩
  refine { ν := ν, p := p, q := q, actual := hp, replaced := hq
           F := fun u => if hu : u ∈ Set.Icc b.ell 1 then (h u hu).F else (h 1 h₁).F
           Z := fun u => if hu : u ∈ Set.Icc b.ell 1 then (h u hu).Z else (h 1 h₁).Z
           kept := hkeep, count := ?_, input := hx, trial := hy, residual := ?_,
           transport := ht }
  · intro l
    rw [(h 1 h₁).active l,card_map,hn l]
  · intro u hu
    simp only [dite_eq_left hu]
    exact residual_of_placement f i j m hv hg hn hz hu (h u hu)

end Six.EntranceReal.RealFlow
