import Six.OutputSecondPair
import Six.OutputErrorSchedule
import Six.HighSeed

/-! The prediction loss and the signed amplitude increment determine
the two error entries before either of the remaining costs is chosen. -/

noncomputable section
namespace Six.OutputSecond
open Letters.Channel PilotCharge FrameLabel FramePilotRef Comparison Real
  Frames FrameCov FrameClean TerminalRows PhasePrice FrameBridge

section One

variable {n : ℕ} {k : Constants} {v : Reference} {t : Scales k v}
    {P Q : Space n →ₗ[ℝ] Space n} {x y : Word n}
    {d : Planes.Decomposition P Q} {j : Bool}
    (T : Table t x d (width k v.g) (!j)) (U : Table t y d (width k v.g) j)
    (a : ℝ) (f : Frame) (i z : Row) (u : ℝ) {δ : ℝ}

local notation "ww" => width k v.g
local notation "Z" => OutputError.innovation d ww (!j) k v
local notation "b₀" => bSq d ww
local notation "K" => OutputError.scoreRate (k.θ+u) t.ξ k.res

def estimates : Prop :=
  ∃ E A : ℝ, High T U a (E+Z) A f z ∧ 0 ≤ E ∧
    E ≤ OutputError.pilotRate t.ξ k.res K * (1+OutputError.d v.g) * (OutputError.M v z i + f.B) ∧
    v.a*A ≤ OutputError.amplitude v f i z (6*((√K+3)+2)) b₀ (OutputError.weight v b₀)

theorem choose_error (hv : Valid v δ) (hu' : k.θ + u < 1)
    (hr : OutputError.constant k.θ u k.γ t.ξ k.res ≤ k.fine)
    (h : estimates T U a f i z u) :
    ∃ e : ℝ, ∀ i' z' : Row, z'.eB = z.eB → i'.eB = i.eB →
      OutputError.M v z' i' = OutputError.M v z i → i'.err = e → Inputs T U a f i' z' u := by
  obtain ⟨E,A,hh,hn,he,ha⟩ := h
  have hk := OutputError.scoreRate_nonneg hu' t.ξ_pos k.res_nonneg
  refine ⟨OutputError.cost k v f z (lowCost y d ww j v) (E+Z) A,?_⟩
  intro i' z' hz hi hm hcost
  refine ⟨E,A,OutputError.pilotRate t.ξ k.res K,6*((√K+3)+2),OutputError.weight v b₀,?_,
    (OutputError.rates_nonneg t.ξ_pos k.res_nonneg hk).2,by positivity,hr,hn,?_,
    OutputError.weight_nonneg d ww hv,le_rfl,?_,?_⟩
  · unfold High OutputError.rotation
    rw [hz]
    exact hh
  · rw [hm]
    exact he
  · unfold OutputError.amplitude
    rw [hi,hz,hm]
    exact ha
  · unfold OutputError.cost OutputError.rotation
    rw [hz]
    exact hcost

end One

section Both

variable {n : ℕ} (x y : Word n) (k : Constants) (v : Reference)
    (d : Planes.Decomposition (low x v.g) (low y v.g))
    {δ : ℝ} (hv : Valid v δ) (a₁ a₂ : ℝ)
    {t : Scales k v}
    (T : Table t x d (width k v.g) false) (U : Table t y d (width k v.g) true)
    (b : Heats) (u : ℝ) (hu : 0 ≤ u) (hu' : k.θ + u < 1)

local notation "f" => common x y k v d
local notation "L₁" => read₁ x y k v d hv a₁ T U b u hu hu'
local notation "L₂" => read₂ x y k v d hv a₂ T U b u hu hu'
local notation "i₀" => initialRow 0 0 0

set_option maxHeartbeats 650000 in
theorem choose_outputs (hβα : v.β ≤ v.α) (hs : 6*√v.g ≤ k.θ) (hθ : k.θ ≤ 1/2)
    (hr : OutputError.constant k.θ u k.γ t.ξ k.res ≤ k.fine)
    (hw : width k v.g ≤ 1/32) (ha₁ : a₁^2 = v.g) (ha₂ : a₂^2 = v.g)
    (h₁ : estimates (j := true) T U a₁ f (L₁ i₀) (L₂ i₀) u)
    (h₂ : estimates (j := false) U T a₂ f (L₂ i₀) (L₁ i₀) u) :
    ∃ e₁ e₂ : ℝ, ∀ i j : Row,
      (L₁ i).err = e₁ → (L₂ j).err = e₂ →
      FrameResidual.Output k v f (L₁ i) (L₂ j) ∧ FrameResidual.Output k v f (L₂ j) (L₁ i) := by
  obtain ⟨e₁,hf⟩ := choose_error (j := true) T U a₁ f (L₁ i₀) (L₂ i₀) u hv hu' hr h₁
  obtain ⟨e₂,hg⟩ := choose_error (j := false) U T a₂ f (L₂ i₀) (L₁ i₀) u hv hu' hr h₂
  refine ⟨e₁,e₂,?_⟩
  intro i j hi hj
  exact outputs x y k v d hv a₁ a₂ T U i j b u hu hu' hβα hs hθ
    (hw.trans (by norm_num)) ha₁ ha₂ (hf (L₁ i) (L₂ j) rfl rfl rfl hi)
      (hg (L₂ j) (L₁ i) rfl rfl rfl hj)

end Both
end Six.OutputSecond
