import Six.HighJointLaw
import Six.HighEntropy
import Six.HighAllowance
import Six.HighChosen

/-! # The uniform reduction to second output and entropy paths

Choose the heats first and then set the price of each error.
The threshold for the two changes of observation depends only on
these constants.
-/

noncomputable section
namespace Six.TerminalRows

open Comparison Comparison.TwoRows FrameClean FrameBridge FrameLabel PilotCharge
  Letters.Channel Frames FrameCov FrameParameters Filter
open scoped Topology

variable {p : Data} (a : Choice p) (hT : 0 ≤ p.T)

def EntropyNeeded (δ g : ℝ) : Prop :=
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
        ∀ (A : T.PilotDraw) (B : U.PilotDraw), A.Matched → B.Matched →
          Entropy x y a.k v d hv a₁ a₂ T U a.b p.T hT (pilot_lt a) A B a.m

theorem changes_of_estimates (hl : a.lowPrice ≤ a.k.low) (hr : a.weakPrice ≤ a.k.weak)
    {δ : ℝ} (h : ∀ᶠ g in 𝓝[>] (0:ℝ), EntropyNeeded a hT δ g) :
    ∀ᶠ g in 𝓝[>] (0:ℝ), ChangesNeeded a hT δ g := by
  filter_upwards [h, DirectSim.margin_eventually a.b] with g he hf
  intro v hv₀ hv hβα hα hg hu a₁ a₂ ha₁ ha₂ n hn x y hc d w hw hx hy hxy T U
  obtain ⟨A,hA⟩ := T.matched_draw
  obtain ⟨B,hB⟩ := U.matched_draw
  have hh := he v hv₀ hv hβα hα hg hu a₁ a₂ ha₁ ha₂ n hn x y hc d hw hx hy hxy T U A B hA hB
  have hv₁ : v.g*v.r ≤ 1 := by linarith only [hv.hg',mul_le_mul_of_nonneg_left hv.near.r_hi hv.hg.le]
  exact changes_of_entropy x y a.k v d hv a₁ a₂ T U a.b p.T hT (pilot_lt a) A B a.m
    ha₁ ha₂ hc (a.hδ'.le.trans (by norm_num)) a.unit a.decay hu a.shared
    (by rw [hv₀]; exact hf) (a.fit hl hv₁) hr hh

end Six.TerminalRows

namespace Six

open Filter Real Set Letters.Operational FrameParameters
open scoped Topology

theorem six_regimes_of_entropy {p : Data} (hT : 0 ≤ p.T) (a : Choice p)
    (F : ℝ) {δ : ℝ} (hδ : 0 < δ) (hd : δ ≤ 1/100)
    (h : ∀ᶠ g in 𝓝[>] (0:ℝ), TerminalRows.EntropyNeeded (a.priced F) hT δ g) :
    ∃ g₀ : ℝ, 0 < g₀ ∧ ∀ g : ℝ, 0 < g → g < g₀ → ∃ D : Plan g,
      (0 < D.mL ∧ D.mL < D.mS ∧ D.mS < D.mMinus ∧ D.mMinus < D.mPlus ∧
        D.mPlus < g^2*star g) ∧
      (∀ P : ℝ, g^2*P ∈ Ioo D.mMinus D.mPlus → sSup (Separate.rates g P) < D.rate (g^2*P)) ∧
      ∀ a b : ℝ, a^2 = g → b^2 = g →
        (∀ P : ℝ, 0 ≤ P → Achieves a b P (D.rate (g^2*P)) ∧
          sumCapacity a b P P = D.rate (g^2*P)) ∧
        (∀ P Q : ℝ, 0 < P → 0 < Q → (Budgets.Optimal a b P Q ↔
          D.mS ≤ g^2*(P+Q)/2 ∧ g^2*(P+Q)/2 ≤ D.mMinus)) :=
  six_regimes_of_one_choice hT (a.priced F) hδ hd
    (TerminalRows.changes_of_estimates (a.priced F) hT (a.priced_low F) (a.priced_weak F) h)

end Six
