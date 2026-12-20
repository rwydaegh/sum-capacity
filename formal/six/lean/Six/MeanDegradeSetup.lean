import Six.MeanDegradeCosts
import Six.MeanDegradeMarginal
import Six.MeanDegradeRelax
import Six.MeanDegradePaths
import Six.SyncJoinInitial

/-! Identification of all the terms of the synchronized estimate
with the two frame experiments. The displacement is allowed to be
strictly less expensive than the bound in the opposite row. -/

noncomputable section
namespace Six.MeanDegrade

open MeasureTheory ProbabilityTheory Letters.Channel Real Comparison Comparison.TwoRows
  FrameClean FrameBridge FrameLabel PilotCharge TerminalRows SyncJoin SyncComplement
open scoped ENNReal Classical

variable {n : ℕ} {k : Constants} {v : Reference} {t : Scales k v}
    {P Q : Space n →ₗ[ℝ] Space n} {x y : Word n}
    {d : Planes.Decomposition P Q} {w : ℝ} {j : Bool}
    (T : Table t x d w j) (U : Table t y d w (!j))
    (u : ℝ) (f : Frame) (i z : Row) (b : Heats) (m : Smoothing k b)
    (h : PilotCharge.Record x k (design d w j x v) T.s v i z) (o : Observation)

local notation "F" => design d w j x v
local notation "e" => U.disclosure.experiment
local notation "A" => highAxis d w (!j)
local notation "μX" => source x k F T.s h
local notation "r" => frameScale x d w j v k b
local notation "X" => input x k F T.s r
local notation "L" => lowSet x d w j v
local notation "M" => selected x d w j v
local notation "R" => FramePilotRef.powerAt x d w j v (FramePilotRef.power d w j v)
local notation "J" => reading T U u i z b h o

variable {Ξ : Type} [MeasurableSpace Ξ] {ν : Measure Ξ} [IsProbabilityMeasure ν]
    (s : Setup (design d w j x v).dimK (design d w j x v).dimV)
    (Z : Ξ → Space ((design d w j x v).dimK + (design d w j x v).dimV)) (N : Ξ → Space (design d w j x v).dimK)
    (g : Fin (design d w j x v).dimK → ℝ)
    (φ : Space (design d w j x v).dimV ≃ₗᵢ[ℝ] Space (Fintype.card (Frames.active d w (!j) ⊕ Fin U.disclosure.experiment.dim)))
    {c : Base} {p : Margin c} (a : Accuracy p k.ε)

def Matched : Prop :=
  Nonempty (Approximation a (s.before μX ν X Z N g)
    (terminalInfo x k F T.s h s.T b r - FramePilotRef.atHeat x F R (k.θ+s.T))
    (v.p+k.θ) (SyncJoin.hot μX (lowMap x F L M ∘ X) (sideMap x F L M ∘ X) (v.p+k.θ) b.H)
    (s.power ν Z) (s.cov ν Z) (SyncJoin.marginal ν ((sndMap (F).dimK (F).dimV) ∘ Z) 1 1.6))

set_option maxHeartbeats 250000 in
theorem inputs (hc : k.c = p.c) (hl : k.lam = (exp 1)⁻¹-p.c)
    (ht : s.T = u) (hq : s.q = b.q) (hd : s.d = b.d)
    (hz : Measurable Z) (hi : MemLp Z 2 ν)
    (hw : MeasurePreserving (φ ∘ (sndMap (F).dimK (F).dimV) ∘ Z) ν (highWord (original e k v A) b))
    (hn : ((F).dimV : ℝ) = z.n + f.nE)
    (hp : s.power ν Z ≤ v.g*z.T+z.EL)
    (hψ : o.ψ = s.beforePsi μX ν X Z N g) (ho : o.covSq = s.cov ν Z)
    (hs : Start k v f o)
    (hcov : p.C * s.cov ν Z ≤ k.C₁*(k.γ*√v.g*f.u + v.g^2*(z.eB+k.θ*f.B)))
    (he : (J).highEnergy = terminalEnergy k v f z b false + terminalEnergy k v f z b true →
      Nonempty (PathWitness k v f i z b m J))
    (ha : Matched (ν := ν) T i z b h s Z N g a) : Nonempty (Inputs k v f i z b m J) := by
  obtain ⟨hm,hpow⟩ := high_agreement (n := (F).dimK) (m := (F).dimV) φ hz hi (original e k v A) b hw
  rw [normalized] at hpow
  have hei : s.before μX ν X Z N g =
      o.ψ - (z.n+f.nE)*log (b.q+b.d) - b.q/(b.q+b.d)*
        (entranceEnergy e k v A b/b.q-(z.n+f.nE)) := by
    rw [Setup.before,hpow,hn,hq,hd,← hψ]
  unfold Matched at ha
  obtain ⟨q⟩ := enlarge (Classical.choice ha) hp
  rw [hei,ht,← measured_hot x k d w j v b T h,hm,← ho] at q
  rw [← ho] at hcov
  have hs' : Start k v f J :=
    ⟨hs.heat,hs.κ_nonneg,hs.sine_nonneg,hs.sine_le,hs.sine_sum,hs.moment_nonneg⟩
  exact ⟨⟨hs',c,p,a,hc,hl,q,hcov,he⟩⟩

end Six.MeanDegrade
