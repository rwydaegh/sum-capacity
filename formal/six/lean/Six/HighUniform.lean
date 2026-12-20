import Six.HighConclusion
import Six.HighFeasible
import Six.HighCaps

/-! # The uniform conclusion from the two measured entropy estimates

All parameter choices precede the channel gain. The same choice works
for every code length, every slope and every pair of signs.
-/

noncomputable section
namespace Six.TerminalRows

open Comparison Comparison.TwoRows FrameClean FrameBridge FrameLabel PilotCharge
  Letters.Channel Frames FrameCov FrameParameters Filter SyncJoin
open scoped Topology

variable {B R : ℝ} {C : Setup.Calibration B R} (z : Setup.Schedule C) (q : z.Price)
  (a : Choice (z.data q))

def Measurements : Prop :=
  ∀ (v : Reference) (hv : Valid v (1/100)), v.β ≤ v.α → v.α ≤ 10 → z.Ready q a v →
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
        ∀ (A : T.PilotDraw) (D : U.PilotDraw), A.Matched → D.Matched →
          Entropy x y a.k v d hv a₁ a₂ T U a.b z.T z.hT.le (pilot_lt a) A D a.m

theorem ready_for_entropy (h : Measurements z q a) :
    ∀ᶠ g : ℝ in 𝓝[>] 0, EntropyNeeded a z.hT.le (1/100) g := by
  filter_upwards [z.ready q a] with g hr
  intro v he hv hlo hhi
  exact h v hv hlo hhi (hr hv hlo hhi he)

end Six.TerminalRows

namespace Six

open Filter Real Set Letters.Operational FrameParameters SyncJoin
open scoped Topology

theorem six_regimes_of_measurements
    (h : ∀ {B R : ℝ} {C : Setup.Calibration B R} (z : Setup.Schedule C) (q : z.Price),
      Setup.Caps C.base Setup.fixedBand → z.Long → q.N ≤ z.M →
      ∀ a : Choice (z.data q), TerminalRows.Measurements z q a) :
    ∃ g₀ : ℝ, 0 < g₀ ∧ ∀ g : ℝ, 0 < g → g < g₀ → ∃ D : Plan g,
      (0 < D.mL ∧ D.mL < D.mS ∧ D.mS < D.mMinus ∧ D.mMinus < D.mPlus ∧
        D.mPlus < g^2*star g) ∧
      (∀ P : ℝ, g^2*P ∈ Ioo D.mMinus D.mPlus → sSup (Separate.rates g P) < D.rate (g^2*P)) ∧
      ∀ a b : ℝ, a^2 = g → b^2 = g →
        (∀ P : ℝ, 0 ≤ P → Achieves a b P (D.rate (g^2*P)) ∧
          sumCapacity a b P P = D.rate (g^2*P)) ∧
        (∀ P Q : ℝ, 0 < P → 0 < Q → (Budgets.Optimal a b P Q ↔
          D.mS ≤ g^2*(P+Q)/2 ∧ g^2*(P+Q)/2 ≤ D.mMinus)) := by
  obtain ⟨G,hG,hb,⟨C⟩⟩ := Setup.fixed_calibration
  obtain ⟨z⟩ := Setup.schedule C
  obtain ⟨u,hl,q,hq⟩ := z.enlarge
  obtain ⟨a⟩ := FrameParameters.choose (u.data q)
  have he := h u q (Setup.caps C hG hb) hl hq (a.priced 0)
  exact six_regimes_of_entropy u.hT.le a 0 (by norm_num : (0:ℝ) < 1/100) le_rfl
    (TerminalRows.ready_for_entropy u q (a.priced 0) he)

end Six
