import Six.FrameReadings
import Six.FramePilot

/-!
# Geometric inputs to the two-row comparison

Start with the orthogonal planes of the two scaled covariance operators.
The paired angles determine both the loss in power and the weight used
to price it. The terminal observation is only required to have the
correct pilot marginal. Its other coordinates can depend on that pilot.
-/

noncomputable section
namespace Six.FrameBridge

open Real Filter MeasureTheory Letters.Channel Frames FrameCov AngleBridge
open Comparison Comparison.TwoRows
open scoped Topology RealInnerProductSpace

variable {n : ℕ} (x y : Word n) (k : Constants) (v : Reference)

/-- Sufficiently small gains make the angle threshold satisfy both
bounds needed to take the trace of the changed covariance. -/
def width (g : ℝ) := k.γ * √g

theorem width_nonneg (g : ℝ) : 0 ≤ width k g := mul_nonneg k.γ_pos.le (sqrt_nonneg g)

theorem width_eventually : ∀ᶠ g : ℝ in 𝓝[>] 0, width k g ≤ 1 / 32 := by
  have hc : Continuous (width k) := by unfold width; fun_prop
  have h₀ : width k 0 < 1 / 32 := by simp [width]
  exact ((hc.continuousAt.eventually (gt_mem_nhds h₀)).mono
    fun _ h => le_of_lt h).filter_mono nhdsWithin_le_nhds

section Angles

variable {P Q : Space n →ₗ[ℝ] Space n} (d : Planes.Decomposition P Q) (w : ℝ) (j : Bool)

def highAxis (i : active d w j) : Space n := hi i.val.val j

/-- All active directions, including the lines whose contribution cancels. -/
def powerChange : ℝ :=
  (∑ i : active d w j, axisPower x (hi i.val.val j)) -
    ∑ i : active d w j, axisPower x (direct i.val.val j)

end Angles

section Direct

variable {g : ℝ} (d : Planes.Decomposition (low x g) (low y g)) (w : ℝ)

/-- The first word measured along the second sender's matched axes. -/
def direct₁ := blockPower x y d w (fun z => axisPower x (second d (partner d w z)))

/-- The second word measured along the first sender's axes. -/
def direct₂ := blockPower x y d w (fun z => axisPower y (first d w z))

theorem common_power (j : Bool) :
    direct₁ x y d w j j = power₁ x y d w j j ∧
    direct₂ x y d w j j = power₂ x y d w j j := by
  constructor <;> refine Finset.sum_congr rfl fun z _ => ?_ <;>
    by_cases hz : tag d w z = (j,j)
  · simp only [common_axis d w z (by rw [hz])]
  · simp [hz]
  · simp only [common_axis d w z (by rw [hz])]
  · simp [hz]

theorem active₁ :
    powerChange x d w false = power₁ x y d w true false - direct₁ x y d w true false := by
  have ha := active_sum d w false (fun a _ => axisPower x a)
  have hb := active_sum d w false (fun _ b => axisPower x b)
  simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte] at ha hb
  unfold powerChange direct
  simp_rw [← direct_hi]
  exact (congrArg₂ (· - ·) ha hb).symm

theorem active₂ :
    powerChange y d w true = power₂ x y d w false true - direct₂ x y d w false true := by
  have ha := active_sum d w true (fun _ b => axisPower y b)
  have hb := active_sum d w true (fun a _ => axisPower y a)
  simp only [Bool.not_true, ↓reduceIte] at ha hb
  unfold powerChange direct
  simp_rw [← direct_hi]
  exact (congrArg₂ (· - ·) ha hb).symm

theorem passive₁ :
    powerChange x d w false = direct₁ x y d w false true - power₁ x y d w false true := by
  have hd : x.energy = nonLow (direct₁ x y d w) + direct₁ x y d w false false := by
    rw [← axisPower_total x (second d),
      ← Equiv.sum_comp (matching d w) (fun i => axisPower x (second d i))]
    exact blockPower_sum x y d w (fun i => axisPower x (second d (partner d w i)))
  have he := (split₁ x y d w).symm.trans hd
  unfold nonLow at he
  rw [(common_power x y d w false).1, (common_power x y d w true).1] at he
  rw [active₁]
  linarith only [he]

theorem passive₂ :
    powerChange y d w true = direct₂ x y d w true false - power₂ x y d w true false := by
  have hd : y.energy = nonLow (direct₂ x y d w) + direct₂ x y d w false false := by
    rw [← axisPower_total y (first d w)]
    exact blockPower_sum x y d w (fun i => axisPower y (first d w i))
  have he := (split₂ x y d w).symm.trans hd
  unfold nonLow at he
  rw [(common_power x y d w false).2, (common_power x y d w true).2] at he
  rw [active₂]
  linarith only [he]

end Direct

section Assembly

variable (d : Planes.Decomposition (low x v.g) (low y v.g))
    (a₁ a₂ : ℝ) (i j : Row)

/-- The chosen frame and both rows of geometric readings. -/
def common := FrameReadings.frame x y v d (width k v.g) (B_nonneg d (width k v.g))

def measured₁ := FrameReadings.row₁ x y v d (width k v.g) (B_nonneg d (width k v.g)) a₁
  { i with mom := { i.mom with Δ := powerChange x d (width k v.g) false } }

def measured₂ := FrameReadings.row₂ x y v d (width k v.g) (B_nonneg d (width k v.g)) a₂
  { j with mom := { j.mom with Δ := powerChange y d (width k v.g) true } }

/-- The primed excess moments in the angle price are precisely the
direct-frame moments, even on planes where both senders changed to
common axes. -/
theorem moments₁ :
    let w := width k v.g
    let r := measured₁ x y k v d a₁ i
    r.mom.pp = direct₁ x y d w true false - n₁ d w * PhasePrice.P0 v.g v.s ∧
    r.mom.bp = direct₁ x y d w false true - n₂ d w * v.t := by
  simp only [AnglePrice.Moments.pp, AnglePrice.Moments.bp, measured₁, FrameReadings.row₁,
    FrameReadings.receiver]
  constructor
  · rw [active₁ x y]
    ring
  · rw [passive₁ x y]
    ring

theorem moments₂ :
    let w := width k v.g
    let r := measured₂ x y k v d a₂ j
    r.mom.pp = direct₂ x y d w false true - n₂ d w * PhasePrice.P0 v.g v.s ∧
    r.mom.bp = direct₂ x y d w true false - n₁ d w * v.t := by
  simp only [AnglePrice.Moments.pp, AnglePrice.Moments.bp, measured₂, FrameReadings.row₂,
    FrameReadings.receiver]
  constructor
  · rw [active₂ x y]
    ring
  · rw [passive₂ x y]
    ring

theorem geometry₁ {δ : ℝ} (hv : Valid v δ) (hc : Capped v.g 8 x y)
    (hp : Pilot x k v (highAxis d (width k v.g) false) i.G) :
    Geometry v (common x y k v d) (measured₁ x y k v d a₁ i) := by
  obtain ⟨m, p, ν, hν, hi, hj, hG⟩ := hp
  exact geometry_of_frame x y d (width k v.g) false p (ν := ν) hv k.θ_nonneg k.θ_le hc
    rfl rfl hi hj hG rfl rfl

theorem geometry₂ {δ : ℝ} (hv : Valid v δ) (hc : Capped v.g 8 x y)
    (hp : Pilot y k v (highAxis d (width k v.g) true) j.G) :
    Geometry v (common x y k v d) (measured₂ x y k v d a₂ j) := by
  obtain ⟨m, p, ν, hν, hi, hj, hG⟩ := hp
  have hc' : Capped v.g 8 y x := fun z => by rw [add_comm]; exact hc z
  exact geometry_of_frame y x d (width k v.g) true p (ν := ν) hv k.θ_nonneg k.θ_le hc'
    rfl rfl hi hj hG rfl rfl

end Assembly

end Six.FrameBridge
