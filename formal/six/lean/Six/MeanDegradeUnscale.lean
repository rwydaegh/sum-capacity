import Six.MeanDegradeLive
import Six.MeanDegradeDrawn
import Six.DirectSimCentered

import Six.MeanDegradeSlots
import Six.MeanDegradeObserve

/-! A static and a moving center built from two independent words.
Undo the endpoint units separately on the two words so that the
trial centers return to the physical readings at the last amplitude. -/

noncomputable section
namespace Six.MeanDegrade

open MeasureTheory ProbabilityTheory Letters.Channel GaussianInputs Real
  Comparison FrameBridge Frames FrameLabel HeatBlocks Finset SyncJoin
open scoped ENNReal Classical RealInnerProductSpace

variable {n a l r p : ℕ} (u : Fin a ⊕ Fin l ≃ Fin p)

def splitMap : Space p →L[ℝ] Space a × Space l :=
  (unstack a l).toContinuousLinearMap.comp (perm u).toContinuousLinearEquiv.toContinuousLinearMap

def staticMap (r : ℕ) : Space (p+r) →L[ℝ] (Space a × Space l) × Space r :=
  ((splitMap u).comp (fstMap p r)).prod (sndMap p r)

variable (σ : Space n ≃ᵐ (Space a × Space l) × Space r)
    (ha : ∀ x y, σ (x+y) = σ x + σ y)
    (hc : ∀ (c : ℝ) x, σ (c • x) = c • σ x)

def undoAxes (ha : ∀ x y, σ (x+y) = σ x + σ y)
    (hc : ∀ (c : ℝ) x, σ (c • x) = c • σ x) :
    (Space a × Space l) × Space r →L[ℝ] Space n :=
  LinearMap.toContinuousLinearMap
    { toFun := σ.symm
      map_add' := by
        intro x y
        apply σ.injective
        rw [ha,MeasurableEquiv.apply_symm_apply,MeasurableEquiv.apply_symm_apply,
          MeasurableEquiv.apply_symm_apply]
      map_smul' := by
        intro c x
        apply σ.injective
        rw [MeasurableEquiv.apply_symm_apply]
        exact ((hc c _).trans (congrArg (c • ·) (σ.apply_symm_apply x))).symm }

variable {ι : Type} [Fintype ι] (e : OrthonormalBasis ι ℝ (Space n)) (S T : ι → ℝ)

def static := (inverseRoot e S).comp (undoAxes σ ha hc)

def moving := (FineRotation.diag e (fun i => (T i)⁻¹)).comp (static σ ha hc e S)

theorem restore_amplitude (ht : ∀ i, 0 < T i) (x : Space n) :
    FineRotation.diag e T (FineRotation.diag e (fun i => (T i)⁻¹) x) = x := by
  apply e.repr.injective
  ext i
  simp only [OrthonormalBasis.repr_apply_apply,FineRotation.diag_inner,
    mul_inv_cancel_left₀ (ht i).ne']

theorem rescaled (hs : ∀ i, 0 < S i) (ht : ∀ i, 0 < T i)
    (x y : (Space a × Space l) × Space r) :
    σ (rootMap e S (static σ ha hc e S x +
      FineRotation.diag e T (moving σ ha hc e S T y))) = x+y := by
  change σ (rootMap e S (inverseRoot e S (σ.symm x) +
    FineRotation.diag e T (FineRotation.diag e (fun i => (T i)⁻¹)
      (inverseRoot e S (σ.symm y))))) = _
  rw [restore_amplitude e T ht,map_add,rootMap_inv e S hs,rootMap_inv e S hs,ha,
    MeasurableEquiv.apply_symm_apply,MeasurableEquiv.apply_symm_apply]

end Six.MeanDegrade

/-! The two independent signals in the trial. Their separate second
moments do not require any covariance or derivative assumptions. -/

noncomputable section
namespace Six.MeanDegrade

open MeasureTheory ProbabilityTheory Letters.Channel GaussianInputs Real
  Comparison FrameBridge Frames FrameLabel FrameClean CrossWeak
  TerminalRows HeatBlocks SyncJoin
open scoped ENNReal Classical

variable {n : ℕ} {k : Constants} {v : Reference} {t : Scales k v}
    {P Q : Space n →ₗ[ℝ] Space n} {x : Word n}
    {d : Planes.Decomposition P Q} {w : ℝ} {j : Bool}
    {T : Table t x d w j} (D : T.PilotDraw) (b : Heats)
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (F : Ω → Space (pilotSize d w (!j) + highSize d w (!j)))
    {i z : Row} {f : Frame}

local notation "e" => T.disclosure.experiment
local notation "a" => dA k v b
local notation "c" => dE v b
local notation "m" => highSize d w (!j)
local notation "dimP" => pilotSize d w (!j)
local notation "l" => Fintype.card (lowSet x d w j v)
local notation "h" => Fintype.card (DirectSim.weak d w j)
local notation "X" => T.originalX D.ξ a c
local notation "U" => T.originalU D.ξ
local notation "P₀" => T.originalPair D.ξ a c
local notation "S" => slots d w (!j)
local notation "Ξ₀" => CostLow.Sample T.OriginalPoint l h
local notation "G" => normal m b.d

def opposite (z : (e).Ω) := (bare D z,(P₀ z).2)

theorem opposite_meas : Measurable (opposite D b) :=
  (bare_meas D).prodMk (T.original_meas D.ξ a c D.measurable).snd

theorem opposite_lp : MemLp (opposite D b) 2 (e).law := by
  have ha := (T.originalPair_center D.ξ a c D.joint).1
  have hb := (T.pilot_center D.ξ D.joint).2.1
  have hc := hb.continuousLinearMap_comp (DirectSim.lowSignal d w j x v).toContinuousLinearMap
  have hu := ha.fst.continuousLinearMap_comp
    (weakMap d w j).toContinuousLinearEquiv.toContinuousLinearMap
  have hw := hc.continuousLinearMap_comp
    (lowArrange d w j x v).toContinuousLinearEquiv.toContinuousLinearMap
  exact memLp_prod_iff.mpr ⟨memLp_prod_iff.mpr
    ⟨hu.const_smul (√v.g),hw.const_smul (√v.g)⟩,ha.snd⟩

variable (σ : Space n ≃ᵐ (Space (count d w (!j)) × Space (lowSize d w)) × Space (highSize d w (!j)))
    (ha : ∀ u v, σ (u+v) = σ u + σ v)
    (hc : ∀ (c₀ : ℝ) u, σ (c₀ • u) = c₀ • σ u)
    (H V : d.Index → ℝ)

local notation "E" => FrameLabel.direct d w (!j)
local notation "J" => static σ ha hc E H
local notation "K" => moving σ ha hc E H V
local notation "α" => staticMap S m

def stationary (z : Ω × (e).Ω) := J (α (F z.1))

def mobile (z : Ω × (e).Ω) := K (opposite D b z.2)

local notation "X₀" => stationary (T := T) F σ ha hc H
local notation "Q₀" => mobile (Ω := Ω) D b σ ha hc H V

theorem stationary_meas (hf : Measurable F) : Measurable X₀ :=
  (J).continuous.measurable.comp (((α).continuous.measurable.comp hf).comp measurable_fst)

omit [IsProbabilityMeasure μ] in
theorem stationary_lp (hi : MemLp F 2 μ) : MemLp X₀ 2 (μ.prod (e).law) :=
  ((hi.continuousLinearMap_comp α).comp_fst (e).law).continuousLinearMap_comp J

theorem mobile_meas : Measurable Q₀ :=
  (K).continuous.measurable.comp ((opposite_meas D b).comp measurable_snd)

theorem mobile_lp : MemLp Q₀ 2 (μ.prod (e).law) :=
  ((opposite_lp D b).comp_snd μ).continuousLinearMap_comp K

end Six.MeanDegrade
