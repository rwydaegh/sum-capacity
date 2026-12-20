import Six.OutputSecondPrediction
import Six.OutputSecondPaid
import Six.OutputSecondSwitch
import Six.OutputAxesCorrection

/-! The two experiments have the same joint observation law. Continue
the direct pilot on the transmitted message space. Then return to the
posterior space, where the three remaining readings have already been
priced. The only outstanding term is the actual entropy increment. -/

noncomputable section
namespace Six.OutputSecond
open Letters Letters.Channel GaussianInputs FrameLabel TerminalRows Comparison FrameClean PilotCharge
  MeasureTheory InformationTheory PhasePrice Real ProbabilityTheory FrameBridge Canonical
open scoped ENNReal ProbabilityTheory Classical

variable {n : ℕ} {k : Constants} {v : Reference} {t : Scales k v}
    {P Q : Space n →ₗ[ℝ] Space n} {x y : Word n}
    {d : Planes.Decomposition P Q} {j : Bool}
    (T : Table t x d (width k v.g) (!j)) (U : Table t y d (width k v.g) j)
    (a : ℝ) (f : Frame) (i z : Row) (u : ℝ)
    (hv : Valid v (1/100)) (h : Facts T U a f i z u)

local notation "ww" => width k v.g
local notation "F" => design d ww (!j) x v
local notation "G" => design d ww j y v
local notation "S" => activeSet y d ww j v
local notation "b" => MeanDegrade.count d ww j
local notation "m" => dimA x d ww (!j) v
local notation "l" => dimL x d ww (!j) v
local notation "p" => Fintype.card (parts d ww (!j))
local notation "R" => primeArrange y d ww j v
local notation "D" => OutputError.d v.g
local notation "μ" => sample y k G U.s h.right S b
local notation "Ω" => State y G S b
local notation "O" => observed x y d ww j v k
local notation "C" => data y k G U.s S R D t.ξ
local notation "L" => label y G S b
local notation "I" => letter y G S b
local notation "Z" => privateNoise y G S b
local notation "CN" => (fun ω : Ω => (C ω,L ω))
local notation "J" => primeSplit x y d ww j v
local notation "X" => (Prod.fst ∘ cleanSplit x d ww j v ∘ O)
local notation "X₀" => (Prod.fst ∘ J ∘ O)
local notation "Y₀" => (Prod.snd ∘ J ∘ O)
local notation "H" => restSplit d ww j
local notation "M₀" => (fun l₀ => Prod.fst ((H) (tagMean x k F T.s l₀)))
local notation "Δ" => increment (j := j) T a μ C O M₀
local notation "bb" => blocks x y d ww j v
local notation "ν" => Measure.prod x.p.dist (normal l k.θ)
local notation "K" => OutputError.scoreRate (k.θ+u) t.ξ k.res
open OutputError.Pilot

local notation "Ξ" => Extended y G S b
local notation "τ" => extendedLaw y G S b
local notation "π₀" => lifted y k G U.s h.right S b
local notation "Y" => message y G S b
local notation "e" => activeBasis x d ww (!j) v
local notation "B" => (fun j₀ => Prod.snd (channels x d ww j v (y.X j₀)))
local notation "CC" => (C ∘ π₀)
local notation "OO" => (O ∘ π₀)
local notation "ZZ" => (Z ∘ π₀)
local notation "A" => (fun w₀ : Ξ => ((CN (π₀ w₀),I (π₀ w₀)),Y w₀))
local notation "AA" => ((Side y G S b × Tag y G) × Fin (PilotCharge.Design.count G)) × y.I
local notation "W" => (fun w₀ : Ξ => Prod.snd (OutputError.orient (1-k.θ) D w₀))
local notation "R₀" => OutputError.Pilot.remainder x y d ww j v k U.s h.right t.ξ
local notation "Z₀" => realNoise x y d ww j v k U.s h.right
local notation "F₀" => onAir x y d ww j v k U.s h.right t.ξ

local notation "E₀" => (∫ ω, ‖R₀ ω‖^2 ∂τ)

include hv in
set_option maxHeartbeats 550000 in
theorem transferred :
    mi τ OO CC ≠ ∞ ∧
    restEntropy («r» := p) («l» := l) («m» := m) bb τ ν k a Prod.fst Prod.snd OO CC +
      2 * (mi τ OO CC).toReal ≤
      T.info + (Frames.count d ww (!j) j : ℝ) * log v.g +
      (cleanHigh y d ww j v - givenLabel y d ww j v U) +
      shared T U a + Δ + OutputError.rotation k v f z := by
  have hc := data_meas y k G U.s h.right S R D t.ξ
  have ho := observed_meas x y d ww j v k
  have hp := lifted_law y k G U.s h.right S b
  have hd : Draw x ν Prod.fst Prod.snd k.θ := MeasurePreserving.id _
  have hj : (τ).map (fun ω => (OO ω,CC ω)) = (μ).map (fun ω => (O ω,C ω)) := by
    have hh := Measure.map_map (ho.prodMk hc) hp.measurable («μ» := τ)
    rw [hp.map_eq] at hh
    exact hh.symm
  obtain ⟨_,h₁,h₂⟩ := switch_sample k bb a τ μ ν hd
    (ho.comp hp.measurable) (hc.comp hp.measurable) ho hc hj
  rw [h₁,h₂]
  exact paid_remainder T U a f i z u hv h (physical_correction T U a f i z u hv h)

include hv in
set_option maxHeartbeats 550000 in
theorem measured_high :
    High T U a (E₀ + OutputError.innovation d ww (!j) k v) Δ f z ∧
    0 ≤ E₀ ∧ E₀ ≤ OutputError.pilotRate t.ξ k.res K *
      (1+D) * (OutputError.M v z i + f.B) := by
  obtain ⟨hf,hr,hR,hF,he,hE⟩ := estimated_reading T U a f i z u hv h
  obtain ⟨V,hV,hI,hJ,hcost⟩ := predictable_noise T U a f i z u hv h hf he
  have ho := (seeded_output x y d ww j v k U.s h.right t.θ_pos).1
  have hc := (data_meas y k G U.s h.right S R D t.ξ).comp (lifted_law y k G U.s h.right S b).measurable
  have hd : Draw x ν Prod.fst Prod.snd k.θ := MeasurePreserving.id _
  have hz := seeded_active x y d ww j v k U.s h.right t.θ_pos
  obtain ⟨hi,hp⟩ := transferred T U a f i z u hv h
  refine ⟨?_,integral_nonneg (fun _ => sq_nonneg _),hE⟩
  rw [← hcost]
  exact high_after_pilot T U a bb τ ν hv h.hβα h.hs h.ha ho hd hc hf hr hR hF hz hV hI hJ he hi hp

include hv in
theorem estimates_of_increment
    (hΔ : v.a*Δ ≤ OutputError.amplitude v f i z (6*((√K+3)+2))
      (Frames.bSq d ww) (OutputError.weight v (Frames.bSq d ww))) :
    estimates T U a f i z u := by
  obtain ⟨h₁,h₂,h₃⟩ := measured_high T U a f i z u hv h
  exact ⟨_,_,h₁,h₂,h₃,hΔ⟩

end Six.OutputSecond
