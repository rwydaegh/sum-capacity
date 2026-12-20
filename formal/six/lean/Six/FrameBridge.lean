import Six.FrameObservation
import Six.FrameOutput
import Six.FrameLabel

/-!
# From individual estimates to the two-row comparison

The input has a spectral decomposition for both words and separate
observation experiments for their normalized pilots and conditional
means. The gain threshold depends only on the chosen constants.
-/

noncomputable section
namespace Six.FrameBridge

open Real Filter Letters.Channel Frames FrameCov
open Comparison Comparison.TwoRows
open scoped Topology

variable {n : ℕ} (x y : Word n) (k : Constants) (v : Reference)

section Assembly

variable (d : Planes.Decomposition (low x v.g) (low y v.g))
    (a₁ a₂ : ℝ) (i j : Row)

/-- Use the full divergence of the measured output. In each row the
terminal loss and the residual moments come from one disclosure. -/
def input₁ {δ : ℝ} (hv : Valid v δ) (l : Disclosure x d (width k v.g) false) : Row :=
  { l.update k v i with
    D := FrameOutput.D₁ x y k v d a₁
    hD := FrameOutput.D₁_nonneg x y k v d a₁ hv }

def input₂ {δ : ℝ} (hv : Valid v δ) (r : Disclosure y d (width k v.g) true) : Row :=
  { r.update k v j with
    D := FrameOutput.D₂ x y k v d a₂
    hD := FrameOutput.D₂_nonneg x y k v d a₂ hv }

variable (b : Heats) (m : Smoothing k b)

/-- Information estimates that are separate from the spectral geometry. -/
structure Estimates (f : Frame) (r s : Row) : Prop where
  transport₁ : Transport k v f r s
  transport₂ : Transport k v f s r
  other₁ : FrameLabel.Facts d (width k v.g) false x v k f r s
  other₂ : FrameLabel.Facts d (width k v.g) true y v k f s r
  path₁ : ∃ obs, SyncFacts k v f r s b obs ∧ Nonempty (PathWitness k v f r s b m obs)
  path₂ : ∃ obs, SyncFacts k v f s r b obs ∧ Nonempty (PathWitness k v f s r b m obs)

theorem word_bounds {δ : ℝ} (hv : Valid v δ) (hc : Capped v.g 8 x y)
    (hw : width k v.g ≤ 1 / 32)
    (ha₁ : a₁^2 = v.g) (ha₂ : a₂^2 = v.g)
    (hD₁ : i.D ≤ FrameOutput.D₁ x y k v d a₁) (hD₂ : j.D ≤ FrameOutput.D₂ x y k v d a₂)
    (hx : Pilot x k v (highAxis d (width k v.g) false) i.G)
    (hy : Pilot y k v (highAxis d (width k v.g) true) j.G)
    (h : Estimates x y k v d b m (common x y k v d)
      (measured₁ x y k v d a₁ i) (measured₂ x y k v d a₂ j)) :
    WordBounds k v (common x y k v d)
      (measured₁ x y k v d a₁ i) (measured₂ x y k v d a₂ j) b m a₁ a₂ x y := by
  let w := width k v.g
  let r : Row := { i with mom := { i.mom with Δ := powerChange x d w false } }
  let s : Row := { j with mom := { j.mom with Δ := powerChange y d w true } }
  have hw' : w ≤ 1 / 2 := by dsimp [w]; linarith only [hw]
  have hw'' : 8 * w ≤ 1 / 4 := by dsimp [w]; linarith only [hw]
  exact ⟨⟨FrameReadings.dimensions x y v d w (B_nonneg d w) a₁ a₂ r s,
    FrameReadings.high_bound x y v d w (B_nonneg d w) a₁ a₂ r s hv.hg.le hc (by norm_num)
      (width_nonneg k _) hw' hw'',
    FrameReadings.readings₁ x y v d w (B_nonneg d w) a₁ a₂ r s,
    FrameReadings.readings₂ x y v d w (B_nonneg d w) a₁ a₂ r s,
    h.transport₁, h.transport₂,
    geometry₁ x y k v d a₁ i hv hc hx, geometry₂ x y k v d a₂ j hv hc hy⟩,
    PilotCharge.estimates k v _ _ _ x (FrameLabel.facts d w false x v h.other₁ hv.hg)
      (FrameOutput.full₁ x y k v d a₁ a₂ i j hv ha₁ hD₁),
    PilotCharge.estimates k v _ _ _ y (FrameLabel.facts d w true y v h.other₂ hv.hg)
      (FrameOutput.full₂ x y k v d a₁ a₂ i j hv ha₂ hD₂),
    h.path₁, h.path₂⟩

end Assembly

section SmallGain

variable (b : Heats) (m : Smoothing k b)

/-- Information estimates to be checked on the spectral frame. The
three covariance inequalities are available as inputs to those estimates. -/
def Hypotheses (δ g : ℝ) : Prop :=
  ∀ (v : Reference), v.g = g → ∀ hv : Valid v δ, v.β ≤ v.α → v.α ≤ 10 →
    ∀ a₁ a₂ : ℝ, a₁^2 = v.g → a₂^2 = v.g →
    ∀ n : ℕ, 0 < n → ∀ x y : Word n, Capped v.g 8 x y →
    ∀ d : Planes.Decomposition (low x v.g) (low y v.g),
      let w := width k v.g
      w ≤ 1 / 32 →
      FrameCov.Bounds x v.g (newLow d w) → FrameCov.Bounds y v.g (low y v.g) →
      (∀ {ι ι' : Type} [Fintype ι] [Fintype ι']
          (e : OrthonormalBasis ι ℝ (Space n)) (f : OrthonormalBasis ι' ℝ (Space n)),
        crossSq x v.g (newLow d w) e + crossSq y v.g (low y v.g) f ≤
          8^2 * w * (u d w : ℝ)) →
      ∃ (l : Disclosure x d w false) (r : Disclosure y d w true) (i j : Row),
        Estimates x y k v d b m (common x y k v d)
          (measured₁ x y k v d a₁ (input₁ x y k v d a₁ i hv l))
          (measured₂ x y k v d a₂ (input₂ x y k v d a₂ j hv r))

theorem components_of_width {δ g : ℝ} (hδ : δ ≤ 1/100) (hg : 0 < g) (hg' : g < 1/100)
    (hw : width k g ≤ 1/32) (h : Hypotheses k b m δ g) : Components k b m δ g := by
  intro a₁ a₂ β α q z r s t p ha₁ ha₂ hn hβα hα hp hl n hn' x y hc
  let v : Reference := ⟨g,β,α,q,z,r,s,t,p⟩
  have hv : Valid v δ := ⟨hg,hg',hδ,hn,hp,hl⟩
  obtain ⟨d⟩ := exists_decomposition x y g
  obtain ⟨hx, hy, hxy⟩ := geometry_cov x y g hg.le hc (by norm_num)
    (width_nonneg k g) (by linarith only [hw]) (by linarith only [hw]) d
  obtain ⟨l, r, i, j, he⟩ := h v rfl hv hβα hα a₁ a₂ ha₁ ha₂ n hn' x y hc d hw hx hy hxy
  exact ⟨_, _, _, word_bounds x y k v d a₁ a₂ (input₁ x y k v d a₁ i hv l)
    (input₂ x y k v d a₂ j hv r) b m hv hc hw ha₁ ha₂ le_rfl le_rfl
    (l.pilot k v i) (r.pilot k v j) he⟩

/-- All the local geometry now follows from the actual finite words.
The pilot marginals follow from the independent-noise construction. -/
theorem components {δ : ℝ} (hδ : δ ≤ 1/100)
    (h : ∀ᶠ g : ℝ in 𝓝[>] 0, Hypotheses k b m δ g) :
    ∀ᶠ g : ℝ in 𝓝[>] 0, Components k b m δ g := by
  filter_upwards [h, width_eventually k, self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show (0:ℝ) < 1/100 by norm_num))]
    with g hs hw hg hg'
  exact components_of_width k b m hδ hg hg' hw hs

end SmallGain

end Six.FrameBridge
