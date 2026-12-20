import Six.MeanWindowLowJoined
import Six.MeanWindowLowNoise
import Six.MeanWindowLowSignal
import Six.DirectSimCentered
import Six.MeanWindowLowEncoded

/-! The low covariance window for the actual joined displacement.
The two displayed small-gain conditions are uniform in the frame and
in its dimensions. -/

noncomputable section
namespace Six.FrameClean.Table

open MeasureTheory ProbabilityTheory Letters.Channel GaussianInputs Comparison Real
  FrameBridge FrameLabel PilotCharge DirectSim CrossWeak MeanWindowLow FrameCov SyncJoin CostLow
open scoped ENNReal ProbabilityTheory Classical RealInnerProductSpace

variable {n : ℕ} {k : Constants} {v : Reference} {t : Scales k v}
    {P Q : Space n →ₗ[ℝ] Space n} {x : Word n}
    {d : Planes.Decomposition P Q} {w : ℝ} {j : Bool}
    (T : Table t x d w j) (ξ : T.disclosure.experiment.Ω → Space n) (b : Heats)
    {R : T.disclosure.experiment.Ω → unitInterval} {δ E : ℝ}

local notation "D" => T.disclosure.experiment
local notation "X" => T.originalX ξ (dA k v b) (dE v b)
local notation "U" => T.originalU ξ
local notation "m" => Fintype.card (parts d w (!j))
local notation "q" => v.t + WeakNoise.variance k v b

section
local notation "l" => Fintype.card (weak d w j)
local notation "p" => Fintype.card (TerminalRows.lowSet x d w j v)

set_option maxHeartbeats 600000 in
theorem low_reading_bound (J : Joined (T.originalBase b) X U (q) (1+v.p) E)
    (hv : Valid v δ) (hg : v.g * (q) ≤ 1/1000) (ht : v.g * (1+v.p) ≤ 1/1000)
    (hb : Bounds x v.g (MeanCov.lowProj d w j))
    (hz : MeasurePreserving (fun ω => ((D).msg ω,ξ ω,R ω)) (D).law
      (x.p.dist.prod ((stdGaussian (Space n)).prod volume)))
    (u : Space l) (y : Space p) :
    v.g * (∫ z, (⟪u,((X) z.1.1).1 - z.2⟫ + ⟪y,(U) z.1.1 - z.1.2⟫)^2 ∂J.law) ≤
      ‖u‖^2 + ‖y‖^2 := by
  let W := HeatBlocks.gaussian (DirectSim.basis l) (weakHeat d w j v k b)
  let H := normal m b.d
  let G := normal p (1-k.θ)
  have he : MeasurePreserving Prod.fst (T.originalBase b) (D).law :=
    measurePreserving_fst (μ := (D).law) (ν := (W.prod H).prod G)
  have hn : MeasurePreserving Prod.snd (T.originalBase b) ((W.prod H).prod G) :=
    measurePreserving_snd (μ := (D).law) (ν := (W.prod H).prod G)
  have hm : MeasurePreserving (D).msg (D).law x.p.dist :=
    (measurePreserving_fst (μ := x.p.dist)
      (ν := (stdGaussian (Space n)).prod (volume : Measure unitInterval))).comp hz
  have hw : MeasurePreserving (fun z => z.2.1.1) (T.originalBase b) W :=
    (measurePreserving_fst (μ := W) (ν := H)).comp
      ((measurePreserving_fst (μ := W.prod H) (ν := G)).comp hn)
  have hl : MeasurePreserving (fun z => z.2.2) (T.originalBase b) G :=
    (measurePreserving_snd (μ := W.prod H) (ν := G)).comp hn
  have hi : v.g * (1-k.θ) ≤ 1/1000 :=
    (mul_le_mul_of_nonneg_left (show 1-k.θ ≤ 1+v.p by linarith only [hv.hp,k.θ_nonneg])
      hv.hg.le).trans ht
  refine MeanWindowLow.joined J (T.originalX_meas ξ _ _ hz.measurable.snd.fst) hv.hg.le
    u y (isotropic u (WeakNoise.positive k v b hv).le hg)
    (isotropic y (add_nonneg zero_le_one hv.hp.le) ht)
    ((MeanWindowLow.signal d w j x v hb u y).comp (hm.comp he))
    ((weak_noise d w j v k b hv hg u).comp hw)
    ((MeanWindowLow.pilot_noise d w j x v k hv ht y).comp ((T.ambient hz).comp he))
    ((isotropic y (sub_nonneg.mpr k.θ_le) hi).comp hl) (fun z => ?_)
  simp only [originalX,originalPair,originalU,pilotWord,Prod.fst_add,Function.comp_apply,
    map_add,map_smul,inner_add_right,real_inner_smul_right]
  ring

end

variable {a l p : ℕ} (e : Fin a ⊕ Fin l ≃ Fin p)
    (A : Space (Fintype.card (weak d w j)) ≃ₗᵢ[ℝ] Space a)
    (L : Space (Fintype.card (TerminalRows.lowSet x d w j v)) ≃ₗᵢ[ℝ] Space l)
    (s : Setup p (Fintype.card (parts d w (!j))))

local notation "Z" => MeanDegrade.second e A L v.g s X U

set_option maxHeartbeats 600000 in
theorem low_window (J : Joined (T.originalBase b) X U (q) (1+v.p) E)
    (hv : Valid v δ) (hg : v.g * (q) ≤ 1/1000) (ht : v.g * (1+v.p) ≤ 1/1000)
    (hb : Bounds x v.g (MeanCov.lowProj d w j))
    (hz : MeasurePreserving (fun ω => ((D).msg ω,ξ ω,R ω)) (D).law
      (x.p.dist.prod ((stdGaussian (Space n)).prod volume)))
    (ha : ∀ i, 2 ≤ s.a i) (u : Fin p → ℝ) :
    form (matrix J.law Z (Fin.castAdd m)) u ≤ 1/2 * ∑ i, u i^2 := by
  have hx := T.originalX_moments ξ (dA k v b) (dE v b) b hz
  have hu := T.originalU_moments ξ b hz
  have hh := MeanDegrade.second_moments e A L v.g J s
    (T.originalX_meas ξ _ _ hz.measurable.snd.fst)
    (T.originalU_meas ξ hz.measurable.snd.fst) hv.hg.le hx.1 hu.1 hx.2 hu.2
  exact encoded e A L v.g J s hv.hg.le ha hh.1
    (T.low_reading_bound ξ b J hv hg ht hb hz) u

end Six.FrameClean.Table
