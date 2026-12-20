import Six.RealFlowTransport
import Six.RealFlowPlacement
import Six.RealFlowPacked

/-! A physical alignment at each path parameter suffices to realize
the full reading. The coupling space is fixed for the whole path. -/
noncomputable section
namespace Six.EntranceReal.RealFlow

open MeasureTheory ProbabilityTheory HeatBlocks Letters.Channel Comparison Comparison.TwoRows
  FrameLabel Finset Real
open scoped RealInnerProductSpace ProbabilityTheory

variable {ι J A κ Ω Ω' : Type} [Fintype ι] [Fintype J] [MeasurableSpace A]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] {n : ℕ}
    [Fintype κ] [DecidableEq κ] [MeasurableSpace Ω] [MeasurableSpace Ω']
    {k : Constants} {v : Reference} {b : Heats} {u : ℝ}
    {row : κ → Option Bool} {e : OrthonormalBasis κ ℝ (Space n)}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ρ : Measure Ω'} [IsProbabilityMeasure ρ]
    {X Q : Ω → Space n} {Y Q' : Ω' → Space n} {S T : κ → ℝ}
    {K : Finset κ}

local notation "E" => Space n
local notation "V" => Space (Fintype.card K)
local notation "γ" => stdGaussian (Space n)

variable {a : Classes ι J (Space (Fintype.card K)) A}
    (h : Classes.Placement a k v b u row e μ S X Q)

variable {h} {x : Input (Space n) μ} {y : Input (Space n) ρ} {β₀ S₀ : κ → ℝ}

omit [IsProbabilityMeasure μ] [MeasurableSingletonClass ι] in
def Alignment.pack
    (l : Alignment (K := K) h T ρ (y.centers row e k v b β₀ u) y.Q) :
    Alignment (K := K) h T y.law (y.packed.centers row e k v b β₀ u) y.packed.Q where
  I := l.I
  g := l.g
  mg := l.mg
  mq := l.mq
  reference := l.reference
  active := l.active
  insert := l.insert
  kept := l.kept
  split := l.split
  observed := l.observed
  law := by
    refine l.law.trans ?_
    have hp : MeasurePreserving y.pair ρ y.law := ⟨y.pair_meas,rfl⟩
    have hh := hp.prod (MeasurePreserving.id (γ))
    have hm := trialInfo_meas e K T _ _
      (y.packed.measurable row e k v b β₀ u)
      ((activePart row e).continuous.measurable.comp y.packed.mq)
    have hmap := Measure.map_map (μ := ρ.prod γ) hm hh.measurable
    rw [hh.map_eq] at hmap
    exact hmap.symm

local notation "Ξ" => CoupledSpace Ω (E × E) n (Fintype.card K)
local notation "S" => fun u => extend row S₀ (variance k v b u)
local notation "B" => fun u => extend row S₀ (target k v b u)
local notation "X₀" => x.centers row e k v b β₀
local notation "Y₀" => y.centers row e k v b β₀

set_option maxHeartbeats 1600000 in
theorem experiment_exists (f : Frame) (i j : Row) (m : Smoothing k b)
    {δ : ℝ} (hv : Valid v δ) (hg : 5*v.g ≤ b.η₀)
    (hn : ∀ l, ((univ.filter (fun r => a.row r = l)).card : ℝ) = length f j l)
    (hz : ∀ l, a.inputPower l = noiseExcess v i j l + length f j l * offset v l)
    (hkeep : ∀ r, row r = none → 0 < S₀ r)
    (hx : x.Power row e k v f j) (hy : y.Power row e k v f j)
    (hh : ∀ u ∈ Set.Icc b.ell 1,
      ∃ g : Classes.Placement a k v b u row e μ ((S) u) ((X₀) u) x.Q,
        Nonempty (Alignment (K := K) g ((B) u) ρ ((Y₀) u) y.Q) ∧
        ∀ l, (∑ r ∈ univ.filter (fun r => row r = some l),
          ∫ w, ⟪e r,x.Q w.1⟫ * g.Z.val r w ∂μ.prod γ) = 0) :
    Nonempty (Experiment a k v f i j b row e β₀ S₀ x y.packed (Ξ)) := by
  classical
  choose g hL hc using hh
  have ht (u : ℝ) (hu : u ∈ Set.Icc b.ell 1) :=
    aligned_transport (Classical.choice (hL u hu)).pack m hv hg hu
      (x.lp row e k v b β₀ u) x.iq
      (y.packed.measurable row e k v b β₀ u) (y.packed.lp row e k v b β₀ u)
      y.packed.mq y.packed.iq (hc u hu)
      (residual_of_placement (x := x) (β₀ := β₀) (S₀ := S₀) f i j m hv hg hn hz hu (g u hu)).second
  choose ν hp hq hl using ht
  have h₁ : 1 ∈ Set.Icc b.ell 1 := ⟨by unfold Heats.ell; linarith only [b.η_pos],le_rfl⟩
  let ν' (u : ℝ) := if hu : u ∈ Set.Icc b.ell 1 then ν u hu else ν 1 h₁
  refine ⟨placedExperiment f i j m hv hg hn hz ν' (fun _ z => z.1.1) (fun _ => Prod.snd)
    ?_ ?_ hkeep hx (y.packed_power row e k v f j hy) g ?_⟩
  · intro u
    unfold ν'
    split
    · exact hp u ‹_›
    · exact hp 1 h₁
  · intro u
    unfold ν'
    split
    · exact hq u ‹_›
    · exact hq 1 h₁
  · intro u hu
    have hu' : u ∈ Set.Icc b.ell 1 :=
      ⟨hu.1,hu.2.trans (sub_le_self _ b.η_pos.le)⟩
    simp only [ν',dite_eq_left hu']
    exact Classical.choice (hl u hu')

end Six.EntranceReal.RealFlow
