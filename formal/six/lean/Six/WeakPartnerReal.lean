import Six.WeakPartnerRealSignal
import Six.WeakPartnerRealCost
import Six.DirectSimCanonical

/-! The terminal Gaussian partner in the corrected high coordinates. -/

noncomputable section
namespace Six.FrameClean.Table

open MeasureTheory ProbabilityTheory Letters.Channel GaussianInputs Real Comparison FrameBridge
  FrameLabel Frames AngleBridge AngleGeometry DirectSim HighShared CrossWeak WeakPartnerReal
open scoped Classical RealInnerProductSpace

variable {n : ℕ} {k : Constants} {v : Reference} {t : Scales k v}
    {P Q : Space n →ₗ[ℝ] Space n} {x : Word n}
    {d : Planes.Decomposition P Q} {w : ℝ} {j : Bool}
    (T : Table t x d w j) (ξ : T.disclosure.experiment.Ω → Space n) (b : Heats)
    {z : Row}

local notation "e" => T.disclosure.experiment
local notation "A" => highAxis d w j
local notation "a" => dA k v b
local notation "c" => dE v b
local notation "m" => Fintype.card (parts d w (!j))

theorem high_partner {Y : Measure (Space m)}
    (hξ : ∀ ω i, ⟪A i, ξ ω⟫ = (e).noise ω i)
    (hG : z.G = (e).G k v A)
    (hY : Y = (((e).law.map (fun ω => highSignal d w j a 0 (T.pilotWord ξ ω) +
      warmNoise d w j c (T.directMean ω))).prod (normal m b.d)).map (fun z => z.1 + z.2)) :
    Partner ((Y.prod (normal m (added b))).map (fun z => z.1 + z.2))
      (3 * exp 1 * b.ell) (9 * z.G) := by
  let r := Fintype.card (↥(active d w j) ⊕ Fin (Fintype.card (AngleTerminal.indices d w)))
  let μ : Measure (Space r) := MeanDegrade.original e k v A
  let : IsProbabilityMeasure μ := MeanDegrade.original_probability e k v A
  have he := project_heats (positions d w j) b μ
  have hh := terminal_partner (positions d w j) b μ (MeanDegrade.original_finite e k v A)
  rw [← he] at hh
  erw [hY,T.projected_law ξ b hξ,hG]
  exact hh

theorem original_high_partner (hz : Measurable ξ)
    (hξ : ∀ ω i, ⟪A i, ξ ω⟫ = (e).noise ω i)
    (hG : z.G = (e).G k v A) :
    Partner (((T.originalLaw ξ a c b).snd.prod (normal m (added b))).map
      (fun p => p.1 + p.2)) (3 * exp 1 * b.ell) (9 * z.G) :=
  T.high_partner ξ b hξ hG (T.original_snd ξ a c b hz)

end Six.FrameClean.Table
