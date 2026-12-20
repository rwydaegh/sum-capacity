import Six.HighOutputFacts
import Six.OutputSecondBind
import Six.OutputSecondComponent
import Six.OutputAxesSeeded
import Six.OutputAxesExtended

/-! A standard Gaussian innovation independent of the disclosed data,
the original message and the other receiver blocks jointly. Its exact
displacement is measured on the same experiment as the predictor. -/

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

include hv in
set_option maxHeartbeats 450000 in
theorem pilot_innovation :
    ∃ V : Ξ → Space m, MeasurePreserving V τ (stdGaussian (Space m)) ∧
      IndepFun V (fun ω => (A ω,(OO ω).1)) τ ∧
      (∫ ω, ‖(OO ω).2 - B (Y ω) - V ω‖^2 ∂τ) = OutputError.innovation d ww (!j) k v := by
  let U₀ := Side y G S b × Tag y G
  let M := saved y k G S R D
  let σ := seedLaw y G S
  let ψ := link y k G U.s h.right S
  have hp := lifted_law y k G U.s h.right S b
  have hψ := link_law y k G U.s h.right S
  have hc := data_meas y k G U.s h.right S R D t.ξ
  have hl := label_meas y G S b
  have hi := Canonical.letter_meas y G S b
  have hz := private_law y k G U.s h.right S b
  have hξ : Measurable A :=
    (((hc.prodMk hl).prodMk hi).comp hp.measurable).prodMk (message_meas y G S b)
  have ht : k.θ < 1 := by linarith only [h.hθ]
  have hd := OutputError.d_pos hv.hg
  obtain ⟨hw,hw',hm,_,he⟩ :=
    innovation_over y k G U.s h.right S σ ψ R D t.ξ hψ ht hd
  let projectSeed := fun w₀ : U₀ × Seed y G S =>
    (((w₀.1,(G).code (seedCode y G S w₀.2)),seedCode y G S w₀.2),w₀.2.2)
  have hy : Measurable (fun w₀ : U₀ × Seed y G S => seedCode y G S w₀.2) :=
    measurable_snd.fst.fst.fst
  have hj : Measurable projectSeed :=
    ((measurable_fst.prodMk ((measurable_of_finite (G).code).comp hy)).prodMk hy).prodMk
      measurable_snd.snd
  have hpair : IndepFun W (fun z₀ => (A z₀,ZZ z₀)) τ := hw'.comp measurable_id hj
  have hraw := pair_source τ hξ hw (hz.comp hp) hpair
    (private_indep y k G U.s h.right S R D t.ξ)
  let center := fun q : AA => (M q.1.1,(G).symbol q.1.2)
  let signal := fun q : AA => B q.2
  have hcenter : Measurable center := (hm.comp measurable_fst.fst).prodMk
    ((measurable_of_finite (G).symbol).comp measurable_fst.snd)
  have hsignal : Measurable signal := (measurable_of_finite B).comp measurable_snd
  have hO (ω : Ξ) : (J) (OO ω) =
      center (A ω) + (√(OutputError.v₀ k.θ D) • W ω,ZZ ω) := by
    change (J) ((O) ((π₀) ω)) = _
    rw [observed_prime]
    exact Prod.ext ((he ω).trans (add_comm _ _)) rfl
  have hZ := seeded_active x y d ww j v k U.s h.right t.θ_pos
  obtain ⟨h₁,h₂,h₃⟩ := component J e (OutputError.sine d ww (!j)) τ t.θ_pos ht hd
    (primeSplit_add x y d ww j v) (primeSplit_norm x y d ww j v) (primeSplit_dual x y d ww j v)
    hξ hcenter hsignal hraw hO hZ
  exact ⟨_,h₁,h₂,h₃⟩

end Six.OutputSecond
