import Six.OutputSecondSeed
import Six.OutputErrorPrediction
import Six.OutputSecondActual

/-! The transmitted message and the prediction target are retained
together. The same innovation that is independent of the side readings
is therefore independent of the prediction error. -/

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

include hv in
set_option maxHeartbeats 550000 in
theorem estimated_reading :
    Measurable F₀ ∧ Measurable R₀ ∧ MemLp R₀ 2 τ ∧ MemLp (F₀ ∘ CC) 2 τ ∧
    (∀ ω, (OO ω).2 = R₀ ω + Z₀ ω + F₀ (CC ω)) ∧
    (∫ ω, ‖R₀ ω‖^2 ∂τ) ≤
      OutputError.pilotRate t.ξ k.res K * (1+D) * (OutputError.M v z i + f.B) := by
  have hk := OutputError.scoreRate_nonneg h.hu' t.ξ_pos k.res_nonneg
  have hr := frame_score y k d ww j U.s h.right hv t.θ_pos h.hu_pos h.hu' t.ξ_pos t.ξ_small
    h.hx h.hJ h.hD h.hres h.hR
  exact on_air x y d ww j v k U.s h.right t.ξ t.θ_pos hv.hg t.ξ_pos hk h.hB
    (h.opposite.trans U.measured.2) hr.2

include hv in
set_option maxHeartbeats 550000 in
theorem predictable_noise
    (hf : Measurable F₀)
    (he : ∀ ω, (OO ω).2 = R₀ ω + Z₀ ω + F₀ (CC ω)) :
    ∃ V : Ξ → Space m, MeasurePreserving V τ (stdGaussian (Space m)) ∧
      IndepFun R₀ V τ ∧ IndepFun (fun ω => (CC ω,(OO ω).1)) V τ ∧
      risk τ R₀ Z₀ V = (∫ ω, ‖R₀ ω‖^2 ∂τ) + OutputError.innovation d ww (!j) k v := by
  obtain ⟨V,hV,hI,hcost⟩ := pilot_innovation T U a f i z u hv h
  let estimate := fun w₀ : AA × Space p => B w₀.1.2 - F₀ w₀.1.1.1.1
  let side := fun w₀ : AA × Space p => (w₀.1.1.1.1,w₀.2)
  have he' : Measurable estimate :=
    ((measurable_of_finite B).comp measurable_fst.snd).sub (hf.comp measurable_fst.fst.fst.fst)
  have hs : Measurable side := measurable_fst.fst.fst.fst.prodMk measurable_snd
  have hr : R₀ = estimate ∘ (fun ω => (A ω,(OO ω).1)) := by
    funext ω
    have hh : (OO ω).2 = R₀ ω + ((OO ω).2 - B (Y ω)) + F₀ (CC ω) := he ω
    change R₀ ω = B (Y ω) - F₀ (CC ω)
    calc
      _ = (R₀ ω + ((OO ω).2 - B (Y ω)) + F₀ (CC ω)) - (OO ω).2 +
          B (Y ω) - F₀ (CC ω) := by abel
      _ = _ := by rw [← hh,sub_self,zero_add]
  refine ⟨V,hV,?_,(hI.comp measurable_id hs).symm,?_⟩
  · rw [hr]
    exact (hI.comp measurable_id he').symm
  · exact congrArg ((∫ ω, ‖R₀ ω‖^2 ∂τ) + ·) hcost

end Six.OutputSecond
