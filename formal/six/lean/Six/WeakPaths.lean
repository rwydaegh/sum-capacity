import Six.WeakTrials
import Six.HotPair

/-!
# Reduction to the two changes of observation

The terminal divergence is computed from each table. The output
divergence is computed from the actual words. The two remaining
distance estimates give both transport inequalities.
-/

noncomputable section
namespace Six.TerminalRows

open Real Comparison Comparison.TwoRows FrameClean FrameBridge FrameLabel PilotCharge
  Letters.Channel Frames FrameCov FrameParameters Filter
open scoped Topology

section Rows

variable {n : ℕ} (x y : Word n) (k : Constants) (v : Reference)
    (d : Planes.Decomposition (low x v.g) (low y v.g))
    {δ : ℝ} (hv : Valid v δ) (a₁ a₂ : ℝ)
    {t : Scales k v}
    (T : Table t x d (width k v.g) false) (U : Table t y d (width k v.g) true)
    (i j : Row) (b : Heats) (m : Smoothing k b)
    (u : ℝ) (hu : 0 ≤ u) (hu' : k.θ + u < 1)

local notation "f" => common x y k v d
local notation "p₁" => assign (t := t) (x := x) (d := d) (w := width k v.g) (j := false) u hv hu hu'.le (priced T b i)
local notation "p₂" => assign (t := t) (x := y) (d := d) (w := width k v.g) (j := true) u hv hu hu'.le (priced U b j)
local notation "i₁" => FrameResidual.measure T U a₁ hv.hg p₁
local notation "i₂" => FrameResidual.measure U T a₂ hv.hg p₂
local notation "r₁" => firstRow x y k v d hv a₁ T i₁
local notation "r₂" => secondRow x y k v d hv a₂ U i₂

structure Changes : Prop where
  first : WeakNoise.Trials x y k v d false a₁ b f r₁ r₂ u
    (observedLow x d (width k v.g) false v (b.D+4) 1)
  second : WeakNoise.Trials x y k v d true a₂ b f r₂ r₁ u
    (observedLow y d (width k v.g) true v (b.D+4) 1)
  output₁ : FrameResidual.Output k v f r₁ r₂
  output₂ : FrameResidual.Output k v f r₂ r₁
  path₁ : Path T u f r₁ r₂ b m
  path₂ : Path U u f r₂ r₁ b m

set_option maxHeartbeats 600000 in
theorem transport_rows (ha₁ : a₁^2 = v.g) (ha₂ : a₂^2 = v.g)
    (hδ : t.δ ≤ 1) (hW : 1/t.r ≤ t.W) (hk : t.W*t.δ ≤ k.res)
    (hsmall : 64*3*v.g ≤ t.δ*t.r) (hpair : 32*3/t.r ≤ t.W)
    (h : Changes x y k v d hv a₁ a₂ T U i j b m u hu hu') :
    Remaining x y k v d hv a₁ a₂ T U (priced T b i) (priced U b j) b m u hu hu'.le := by
  obtain ⟨hl,hr⟩ := budgets x y k v d hv a₁ a₂ T U i j b u hu hu' ha₁ ha₂ hδ hW hk hsmall hpair
  exact ⟨h.first.sufficient hv hl h.second.nonneg rfl,
    h.second.sufficient hv hr h.first.nonneg rfl,h.output₁,h.output₂,h.path₁,h.path₂⟩

end Rows

variable {p : Data} (a : Choice p) (hT : 0 ≤ p.T)

theorem pilot_lt : a.k.θ + p.T < 1 := by linarith only [a.pilot]

def ChangesNeeded (δ g : ℝ) : Prop :=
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
        ∃ i j : Row, Changes x y a.k v d hv a₁ a₂ T U i j a.b a.m p.T hT (pilot_lt a)

theorem changes_suffice {δ g : ℝ} (h : ChangesNeeded a hT δ g) : Needs a hT δ g := by
  intro v hv₀ hv hβα hα hg hu a₁ a₂ ha₁ ha₂ n hn x y hc d w hw hx hy hxy T U
  obtain ⟨i,j,hij⟩ := h v hv₀ hv hβα hα hg hu a₁ a₂ ha₁ ha₂ n hn x y hc d hw hx hy hxy T U
  exact ⟨_,_,transport_rows x y a.k v d hv a₁ a₂ T U i j a.b a.m p.T hT (pilot_lt a)
    ha₁ ha₂ (a.hδ'.le.trans (by norm_num)) a.unit a.decay hu a.shared hij⟩

end Six.TerminalRows

namespace Six

open Filter Real Set Letters.Operational FrameParameters
open scoped Topology

/-- The two rows no longer assume either final transport inequality.
The signal comparisons, output bounds and entrance paths are hypotheses. -/
theorem six_regimes_of_changes (p : Data) (hT : 0 ≤ p.T)
    (h : ∀ a : Choice p, ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/100 ∧
      ∀ᶠ g in 𝓝[>] (0:ℝ), TerminalRows.ChangesNeeded a hT δ g) :
    ∃ g₀ : ℝ, 0 < g₀ ∧ ∀ g : ℝ, 0 < g → g < g₀ → ∃ D : Plan g,
      (0 < D.mL ∧ D.mL < D.mS ∧ D.mS < D.mMinus ∧ D.mMinus < D.mPlus ∧
        D.mPlus < g^2*star g) ∧
      (∀ P : ℝ, g^2*P ∈ Ioo D.mMinus D.mPlus → sSup (Separate.rates g P) < D.rate (g^2*P)) ∧
      ∀ a b : ℝ, a^2 = g → b^2 = g →
        (∀ P : ℝ, 0 ≤ P → Achieves a b P (D.rate (g^2*P)) ∧
          sumCapacity a b P P = D.rate (g^2*P)) ∧
        (∀ P Q : ℝ, 0 < P → 0 < Q → (Budgets.Optimal a b P Q ↔
          D.mS ≤ g^2*(P+Q)/2 ∧ g^2*(P+Q)/2 ≤ D.mMinus)) := by
  apply six_regimes_of_pilots p hT
  intro a
  obtain ⟨δ,hδ,hd,he⟩ := h a
  exact ⟨δ,hδ,hd,he.mono fun _ hh => TerminalRows.changes_suffice a hT hh⟩

end Six
