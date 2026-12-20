import Six.HighMeasuredEntropy
import Six.HighMaster
import Six.OutputSecondSelect
import Six.EntranceRealEuler

/-! # The two output comparisons suffice on the measured pilot tables -/

noncomputable section
namespace Six.TerminalRows

open Comparison Comparison.TwoRows FrameClean FrameBridge FrameLabel PilotCharge
  Letters.Channel Frames FrameCov FrameParameters Filter SyncJoin

variable {B R : ℝ} {C : Setup.Calibration B R} (z : Setup.Schedule C) (q : z.Price)
  (a : Choice (z.data q))

def Outputs : Prop :=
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
          let f := common x y a.k v d
          let i := read₁ x y a.k v d hv a₁ T U a.b z.T z.hT.le (pilot_lt a) (initialRow 0 0 0)
          let j := read₂ x y a.k v d hv a₂ T U a.b z.T z.hT.le (pilot_lt a) (initialRow 0 0 0)
          OutputSecond.estimates (j := true) T U a₁ f i j z.T ∧
          OutputSecond.estimates (j := false) U T a₂ f j i z.T

set_option maxHeartbeats 1500000 in
theorem measurements_of_outputs (cap : Setup.Caps C.base Setup.fixedBand)
    (hl : z.Long) (hN : q.N ≤ z.M) (h : Outputs z q a) :
    Measurements z q a := by
  intro v hv hβα hα ready hg hsmall a₁ a₂ ha₁ ha₂ n hn x y hc d w hw hx hy hxy T U A D hA hD
  obtain ⟨h₁,h₂⟩ := h v hv hβα hα ready hg hsmall a₁ a₂ ha₁ ha₂ n hn x y hc d
    hw hx hy hxy T U A D hA hD
  apply measured_entropy z q a hv hg ready.limit x y d hc hw a₁ a₂ ha₁ ha₂ T U A D hl hN cap
  · exact OutputSecond.choose_outputs x y a.k v d hv a₁ a₂ T U a.b z.T z.hT.le
      (pilot_lt a) hβα ready.small ready.pilot ready.output hw ha₁ ha₂ h₁ h₂
  · intro i j _ _ _ _
    exact MeanDegrade.euler_pair z q a hv hg ready x y d a₁ a₂ ha₁ ha₂ T U A D i j
      hsmall hA hD

end Six.TerminalRows
