import Six.FrameParameters
import Six.FrameConclusion

/-!
# Reduction to finite-word estimates at fixed scales

Choose all constants independently of the gain. At a small enough gain
the same pilot and label parameters work at every reference and in every
dimension. The estimates below still have to be proved on both rows.
-/

noncomputable section
namespace Six.FrameParameters

open Filter Letters.Channel Frames FrameCov FrameBridge Comparison Comparison.TwoRows FrameClean
open scoped Topology

variable {p : Data} (a : Choice p)

/-- The only estimates here are on the measured finite words and the
two selected disclosures. No local parameter choice is needed. -/
def Estimates (δ g : ℝ) : Prop :=
  ∀ (v : Reference), v.g = g → ∀ hv : Valid v δ, v.β ≤ v.α → v.α ≤ 10 →
    ∀ hg : v.g < a.r/6, 64*3*v.g ≤ a.δ*a.r → ∀ a₁ a₂ : ℝ, a₁^2 = v.g → a₂^2 = v.g →
    ∀ n : ℕ, 0 < n → ∀ x y : Word n, Capped v.g 8 x y →
    ∀ d : Planes.Decomposition (low x v.g) (low y v.g),
      let w := width a.k v.g
      w ≤ 1 / 32 →
      FrameCov.Bounds x v.g (newLow d w) → FrameCov.Bounds y v.g (low y v.g) →
      (∀ {ι ι' : Type} [Fintype ι] [Fintype ι']
          (e : OrthonormalBasis ι ℝ (Space n)) (f : OrthonormalBasis ι' ℝ (Space n)),
        crossSq x v.g (newLow d w) e + crossSq y v.g (low y v.g) f ≤
          8^2 * w * (u d w : ℝ)) →
      ∀ (T : Table (a.scales hv hg) x d w false) (U : Table (a.scales hv hg) y d w true),
        ∃ i j : Row, Pending x y a.k v d hv a₁ a₂ T U i j a.b a.m

theorem sufficient {δ : ℝ} (h : ∀ᶠ g in 𝓝[>] (0:ℝ), Estimates a δ g) :
    ∀ᶠ g in 𝓝[>] (0:ℝ), FrameClean.Hypotheses a.k a.b a.m δ g := by
  have hr : 0 < a.r/6 := div_pos a.hr (by norm_num)
  have hδr : 0 < a.δ*a.r/(64*3) := div_pos (mul_pos a.hδ a.hr) (by norm_num)
  filter_upwards [h, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hr),
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hδr)] with g h hg hu
  intro v hv₀ hv hβα hα a₁ a₂ ha₁ ha₂ n hn x y hc d w hw hx hy hxy
  have hg' : v.g < a.r/6 := hv₀.trans_lt hg
  have hu' : 64*3*v.g ≤ a.δ*a.r := by
    change g < a.δ*a.r/(64*3) at hu
    rw [hv₀, mul_comm]
    exact ((lt_div_iff₀ (by norm_num : (0:ℝ) < 64*3)).mp hu).le
  exact ⟨a.scales hv hg', h v hv₀ hv hβα hα hg' hu' a₁ a₂ ha₁ ha₂ n hn x y hc d hw hx hy hxy⟩

end Six.FrameParameters

namespace Six

open Filter Real Set Letters.Operational FrameParameters
open scoped Topology

theorem six_regimes_of_estimates (p : Data)
    (h : ∀ a : Choice p, ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/100 ∧
      ∀ᶠ g in 𝓝[>] (0:ℝ), FrameParameters.Estimates a δ g) :
    ∃ g₀ : ℝ, 0 < g₀ ∧ ∀ g : ℝ, 0 < g → g < g₀ → ∃ D : Plan g,
      (0 < D.mL ∧ D.mL < D.mS ∧ D.mS < D.mMinus ∧ D.mMinus < D.mPlus ∧
        D.mPlus < g^2*star g) ∧
      (∀ P : ℝ, g^2*P ∈ Ioo D.mMinus D.mPlus → sSup (Separate.rates g P) < D.rate (g^2*P)) ∧
      ∀ a b : ℝ, a^2 = g → b^2 = g →
        (∀ P : ℝ, 0 ≤ P → Achieves a b P (D.rate (g^2*P)) ∧
          sumCapacity a b P P = D.rate (g^2*P)) ∧
        (∀ P Q : ℝ, 0 < P → 0 < Q → (Budgets.Optimal a b P Q ↔
          D.mS ≤ g^2*(P+Q)/2 ∧ g^2*(P+Q)/2 ≤ D.mMinus)) := by
  obtain ⟨a⟩ := FrameParameters.choose p
  obtain ⟨δ, hδ, hd, he⟩ := h a
  exact six_regimes_of_clean a.k a.b a.m a.angle a.absorb a.terminal hδ hd
    (FrameParameters.sufficient a he)

end Six
