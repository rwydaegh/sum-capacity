import Six.MeanDegradeSign
import Six.SyncJoinReduced

/-! Transfer the complete coupling to either interference sign. This
changes the joint reading, so the signed word itself is retained in
the residual estimates. Its covariance matrices are unchanged. -/

noncomputable section
namespace Six.MeanDegrade

open MeasureTheory ProbabilityTheory Letters.Channel GaussianInputs Real
  Comparison FrameBridge Frames FrameLabel SyncJoin HeatBlocks
open scoped ENNReal Classical

section Window
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {n m k : ℕ} {Z : Ω → Space (n+m)} (c : ℝ) (hc : c^2 = 1)

include hc in
theorem signed_matrix (f : Fin k → Fin (n+m)) :
    matrix μ (signed c Z) f = matrix μ Z f := by
  have he (x y : ℝ) : c*x*(c*y) = x*y := by
    rw [mul_mul_mul_comm,← sq,hc,one_mul]
  funext i j
  simp only [matrix,signed,PiLp.smul_apply,smul_eq_mul,he]

def signed_window {b : SyncComplement.Base} {r : Setup.Band}
    (hc : c^2 = 1) (w : Setup.Window n m μ Z b r) : Setup.Window n m μ (signed c Z) b r := by
  have h : highMatrix (n := n) (m := m) μ (signed c Z) = highMatrix (n := n) (m := m) μ Z :=
    signed_matrix c hc (Fin.natAdd n)
  refine ⟨w.ρ,w.ρ₀,w.K,w.hρ,w.hρ₀,w.hK,w.hM,?_,?_,?_⟩
  · rw [signed_matrix c hc]
    exact w.low
  · rw [h]
    exact w.high
  · rw [h]
    exact w.lower

end Window

variable {n r : ℕ} {P Q : Space n →ₗ[ℝ] Space n} {d : Planes.Decomposition P Q}
    {w : ℝ} {j : Bool} {k : Constants} {v : Reference} {b : Heats} {z : Row}
    {η : Measure (Space r)} {Ξ : Type} [MeasurableSpace Ξ]
    {ν : Measure Ξ} [IsProbabilityMeasure ν]
    {s : Setup (pilotSize d w j) (highSize d w j)}
    {Z : Ξ → Space (pilotSize d w j + highSize d w j)}
    (D : Drawn d w j k v b z η ν s Z) (c : ℝ)

local notation "p" => pilotSize d w j
local notation "m" => highSize d w j
local notation "l" => lowSize d w
local notation "a" => count d w j
local notation "g" => noises d w j k v b
local notation "M" => sndMap p m

theorem flip_pilot (hc : c^2 = 1) :
    MeasurePreserving (fun z => c • z) (pilotNoise d w j k v b) (pilotNoise d w j k v b) :=
  (flip_normal c hc l (v.g*(1-k.θ))).prod
    (flip_gaussian c hc (fun i => v.g+increment d w j k v b i))

theorem split_smul {r t u : ℕ} (e : Fin r ⊕ Fin t ≃ Fin u) (x : Space u) :
    split e (c • x) = c • split e x :=
  map_smul ((unstack r t).toContinuousLinearMap.comp (perm e).toContinuousLinearEquiv.toContinuousLinearMap) c x

set_option maxHeartbeats 650000 in
def Drawn.reflect (hc : c^2 = 1) : Drawn d w j k v b z η ν s (signed c Z) := by
  let φ := (flip c m hc).trans D.reindex
  refine ⟨signed c D.N,signed c D.B,signed c D.W,signed c D.R,φ,
    D.meas.const_smul c,D.noise_meas.const_smul c,D.bare_meas.const_smul c,
    D.high_meas.const_smul c,D.lp.const_smul c,D.bare_lp.const_smul c,?_,?_,?_,?_,?_,?_,?_⟩
  · unfold signed
    rw [integral_smul,D.center,smul_zero]
  · intro ω
    change √s.q • M (c • Z ω) = c • D.W ω
    rw [map_smul,smul_comm,D.high]
  · intro ω
    change split (slots d w j) (s.displacement (c • Z ω)+c • D.N ω) = _
    rw [map_smul,← smul_add,split_smul,D.low,smul_add]
    rfl
  · have h := image_product (X := fun z => (D.B z,D.W z)) (Y := D.R) D.fresh
      (measurable_id.const_smul c) (flip_pilot (d := d) (w := w) (j := j) (k := k)
        (v := v) (b := b) c hc)
    exact h
  · have hp : MeasurePreserving (fun ω => (M (Z ω),D.N ω)) ν
        ((ν.map (M ∘ Z)).prod (gaussian (axes p) g)) :=
      ⟨((M).continuous.measurable.comp D.meas).prodMk D.noise_meas,D.product⟩
    have hh := image_product (X := M ∘ Z) (Y := D.N) hp (measurable_id.const_smul c)
      (flip_gaussian c hc g)
    have he : M ∘ signed c Z = (fun z => c • z) ∘ (M ∘ Z) :=
      funext fun _ => map_smul _ _ _
    rw [he]
    simp only [signed,map_smul]
    exact hh.map_eq
  · have he : φ ∘ M ∘ signed c Z = D.reindex ∘ M ∘ Z := by
      funext ω
      change D.reindex (c • M (c • Z ω)) = _
      rw [map_smul M,sign_twice c hc]
      rfl
    rw [he]
    exact D.marginal
  · rw [signed_power c hc]
    exact D.power

end Six.MeanDegrade
