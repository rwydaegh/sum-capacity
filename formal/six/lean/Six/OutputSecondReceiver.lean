import Six.OutputSecondBlocks
import Six.OutputSecondSample
import Six.OutputSecondReading

/-! Joint distribution of the high reading and the independent low
pilot. The interfering source may include arbitrary label and noise
samples with the correct clean marginal. -/

noncomputable section
namespace Six.OutputSecond
open Letters.Channel GaussianInputs FrameLabel TerminalRows Comparison PilotCharge
  MeasureTheory InformationTheory PhasePrice Real
open scoped ENNReal Classical

variable {n l r m : ℕ} {x y : Word n} {P Q : Space n →ₗ[ℝ] Space n}
    {d : Planes.Decomposition P Q} {w : ℝ} {j : Bool} {v : Reference} {k : Constants}
    {κ : Type} [Fintype κ] [DecidableEq κ]
    (e : OrthonormalBasis κ ℝ (Space n)) (A : Finset κ)
    (b : Arrangement x d w j v y e A l r m)
    {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    (μ : Measure Ω) (ν : Measure Ξ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {I : Ξ → x.I} {N : Ξ → Space l} {O : Ω → Space r × Space m} {δ a : ℝ}

local notation "M" => Measure.prod μ ν
local notation "L" => (fun z : Ω × Ξ => b.pilot.lo (I (Prod.snd z)) + N (Prod.snd z))
local notation "Y" => (fun z : Ω × Ξ => result x a b.rest b.pilot.act (O (Prod.fst z),I (Prod.snd z)))
local notation "B" => (Prod.fst ∘ Y)
local notation "D" => (Prod.snd ∘ Y)

set_option maxHeartbeats 300000 in
private theorem in_blocks (hv : Valid v δ)
    (ha : a^2 = v.g) (ho : MeasurePreserving O μ b.clean) (hd : Draw x ν I N k.θ)
    (hk : pilotKL x y e A a v.p k.θ ≠ ∞) :
    Measurable B ∧ Measurable D ∧ MemLp B 2 M ∧ MemLp D 2 M ∧
    klDiv ((M).map Y) ((normal r v.g).prod (normal m v.g)) ≠ ∞ ∧ mi M L Y ≠ ∞ ∧
    highH x y e A a v.g - 2 * (pilotKL x y e A a v.p k.θ).toReal =
      pairH M B D v.g v.g - 2 * (mi M L Y).toReal -
      2 * (klDiv ((M).map L) (normal l (v.p+k.θ))).toReal := by
  obtain ⟨hi,hn⟩ := Draw.facts x hd
  have hl : Measurable L :=
    (((measurable_of_finite b.pilot.lo).comp hi.measurable).add hn).comp measurable_snd
  have hy : Measurable Y := (result_measurable x a b.rest b.pilot.act).comp
    ((ho.measurable.comp measurable_fst).prodMk (hi.measurable.comp measurable_snd))
  have hj := sample_law μ ν x a b.pilot.lo b.rest b.pilot.act y e A b.low b.high ho hd
    (b.lowNormal k.θ) b.lowWord b.highWord b.add (b.smul a)
  let J := pilot x y e A a k.θ
  let z := projected (x.join y a) e A
  have hp : (J).snd = z.law v.g := high_marginal x y e A a ha k.θ
  have he := pilotKL_eq x y e A a v.p k.θ
  have hb : Measurable B := hy.fst
  have hD : Measurable D := hy.snd
  have h := split_reading (g := v.g) (q := v.p+k.θ) (K := pilotKL x y e A a v.p k.θ) M b.low.toMeasurableEquiv b.high J z hv.hg hl hb hD
    b.size b.energy (b.highNormal v.g) (b.lowNormal (v.p+k.θ)) hj hk he hp
  rw [projected_H x y e A a v.g]
  exact ⟨hb,hD,h⟩

end Six.OutputSecond

namespace Six.OutputSecond
open Letters.Channel GaussianInputs FrameLabel TerminalRows Comparison PilotCharge
  MeasureTheory InformationTheory PhasePrice Real
open scoped ENNReal Classical

variable {n l r m : ℕ} {x y : Word n} {P Q : Space n →ₗ[ℝ] Space n}
    {d : Planes.Decomposition P Q} {w : ℝ} {j : Bool} {v : Reference} {k : Constants}
    (b : Blocks x y d w j v l r m)
    {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    (μ : Measure Ω) (ν : Measure Ξ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {I : Ξ → x.I} {N : Ξ → Space l} {O : Ω → Space r × Space m} {δ a : ℝ}

local notation "M" => Measure.prod μ ν
local notation "A" => lowSet y d w j v
local notation "e" => terminalAxes y (design d w j y v)
local notation "L" => (fun z : Ω × Ξ => b.pilot.lo (I (Prod.snd z)) + N (Prod.snd z))
local notation "Y" => (fun z : Ω × Ξ => result x a b.rest b.pilot.act (O (Prod.fst z),I (Prod.snd z)))
local notation "B" => (Prod.fst ∘ Y)
local notation "D" => (Prod.snd ∘ Y)

set_option maxHeartbeats 96000 in
theorem measured_reading (hv : Valid v δ) (hβα : v.β ≤ v.α) (hs : 6*√v.g ≤ k.θ)
    (ha : a^2 = v.g) (ho : MeasurePreserving O μ b.clean) (hd : Draw x ν I N k.θ) :
    Measurable B ∧ Measurable D ∧ MemLp B 2 M ∧ MemLp D 2 M ∧
    klDiv ((M).map Y) ((normal r v.g).prod (normal m v.g)) ≠ ∞ ∧ mi M L Y ≠ ∞ ∧
    remainder x y d w j k v a =
      pairH M B D v.g v.g - 2 * (mi M L Y).toReal -
      2 * (klDiv ((M).map L) (normal l (v.p+k.θ))).toReal := by
  have hk := (remove_low x y d w j k v a ha hv hβα hs).1
  have h := in_blocks (k := k) e A b μ ν hv ha ho hd hk
  exact h

end Six.OutputSecond
