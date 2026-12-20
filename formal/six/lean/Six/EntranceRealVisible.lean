import Six.EntranceRealActualMean
import Six.EntranceRealSimulate
import Six.EntranceRealBundle
import Six.EntranceRealReading

/-! The two added readings depend only on the interfering table and
fresh noise. Moving the independent direct table to the end of the
experiment exhibits the postprocessing map for every pair of row heats. -/

noncomputable section
namespace Six.EntranceReal.Measured

open Letters Letters.Channel Letters.Entropy Letters.ShiftLaw
  MeasureTheory ProbabilityTheory Comparison Comparison.TwoRows HighExtras
  PilotCharge FrameLabel FrameClean FrameBridge MeanDegrade
open scoped ENNReal ProbabilityTheory Classical

section

variable {A B C D : Type} [MeasurableSpace A] [MeasurableSpace B]
  [MeasurableSpace C] [MeasurableSpace D]

def ungather : (A × B) × (C × D) ≃ᵐ (B × D) × (A × C) where
  toFun z := ((z.1.2,z.2.2),(z.1.1,z.2.1))
  invFun z := ((z.2.1,z.1.1),(z.2.2,z.1.2))
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun := (measurable_fst.snd.prodMk measurable_snd.snd).prodMk
    (measurable_fst.fst.prodMk measurable_snd.fst)
  measurable_invFun := (measurable_snd.fst.prodMk measurable_fst.fst).prodMk
    (measurable_snd.snd.prodMk measurable_fst.snd)

theorem reassemble (μ : Measure A) (ν : Measure B) (κ : Measure C) (ρ : Measure D)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [IsProbabilityMeasure κ] [IsProbabilityMeasure ρ] :
    MeasurePreserving (fun z : ((B × C) × D) × A => (((z.2,z.1.1.1),z.1.1.2),z.1.2))
      (((ν.prod κ).prod ρ).prod μ) (((μ.prod ν).prod κ).prod ρ) :=
  (((measurePreserving_prodAssoc μ ν κ).symm MeasurableEquiv.prodAssoc).prod
    (MeasurePreserving.id ρ)).comp
      (((measurePreserving_prodAssoc μ (ν.prod κ) ρ).symm MeasurableEquiv.prodAssoc).comp
        Measure.measurePreserving_swap)

private theorem decide_read {n : ℕ} (S : Finset (Fin n)) (p : Bool → ℝ) (i : Fin n) :
    p (decide (i ∈ S)) = if i ∈ S then p true else p false := by
  by_cases h : i ∈ S <;> simp [h]

end

variable {n : ℕ} {k : Constants} {v : Reference} {t : Scales k v}
    {P Q : Space n →ₗ[ℝ] Space n} {x y : Word n}
    {d : Planes.Decomposition P Q} {w : ℝ} {i j : Bool}
    {T : Table t x d w i} {U : Table t y d w j}
    {D : U.PilotDraw} {a : ℝ} (h : Bundle T D a)

local notation "F" => FrameLabel.design d w i x v
local notation "G" => FrameLabel.design d w j y v
local notation "A" => T.disclosure.experiment
local notation "B" => U.disclosure.experiment
local notation "S" => FrameCleanRef.shared d w i
local notation "L" => ResidualProject.project d w j
local notation "J" => ResidualProject.order d w i
local notation "I" => Frames.active d w (!j)
local notation "q" => Fintype.card (↥(I) ⊕ Fin 0)
local notation "l" => Fintype.card (bothLow d w)
local notation "W" => (U.disclosure.experiment.Ω × Space q) × Space (q+l)
local notation "μ" => HighExtras.pair U.disclosure.experiment.law q (q+l) k.θ

namespace Bundle

def side (z : W) := HighExtras.tag h.second.read U.weakError (rotatedLow D) z

def combined (z : W × (A).Ω) :=
  HighExtras.tag (h.first.joint h.second) (U.weakError ∘ Prod.snd) (rotatedLow D ∘ Prod.snd)
    (((z.2,z.1.1.1),z.1.1.2),z.1.2)

variable (T U) in
def message (z : W × (A).Ω) :=
  Label.symbol T U (z.2,z.1.1.1)

theorem combined_law :
    h.both.refinement.full.Tagged ((μ).prod (A).law) h.combined (message T U) :=
  MeasurePreserving.comp h.both.joint
    (reassemble (A).law (B).law (GaussianInputs.normal q k.θ) (GaussianInputs.normal (q+l) 1))

theorem bare_law :
    (original T U a).Tagged ((μ).prod (A).law)
      (h.both.refinement.R ∘ h.combined) (message T U) :=
  MeasurePreserving.comp h.both.old
    (measurePreserving_fst.comp (measurePreserving_fst.comp
      (reassemble (A).law (B).law (GaussianInputs.normal q k.θ) (GaussianInputs.normal (q+l) 1))))

theorem side_meas : Measurable h.side :=
  (Classes.Tagged.first _ _ h.one.joint).measurable

set_option maxHeartbeats 750000 in
def visible_at (b : Heats) (m : Smoothing k b) {δ : ℝ} (hv : Valid v δ)
    (hg : 5*v.g ≤ b.η₀) (ha : a^2 = v.g) (u : ℝ) (hu : u ∈ Set.Icc b.ell (1-b.η₀)) :
    h.both.refinement.Visible ((original T U a).S k v b u)
      h.one.refinement.full (variance k v b u true / v.g) := by
  let p := variance k v b u
  have hs : 0 < p true := variance_pos k v b m hv hg (late_mem b hu) true
  let e : Pilots.Side x y F G ≃ᵐ Tag y G × Tag x F := ungather
  let f : Classes.Enlarged (Tag y G) q (q+l) ≃ᵐ Tag y G × Space q × Space (q+l) :=
    MeasurableEquiv.prodAssoc
  let e' := (MeasurableEquiv.prodAssoc (α := Pilots.Side x y F G)
    (β := Space q) (γ := Space (q+l))).trans (e.prodCongr (MeasurableEquiv.refl _))
  let Y (z : (A).Ω) := (interferer T).X (h.first.read z) (code T z)
  have hy : Measurable Y := Classes.Tagged.center_measurable _ _ h.first.tagged
  have hm := f.measurable.comp h.side_meas
  refine Classes.see (original T U a) μ (A).law h.one.refinement.full h.both.refinement
    S J L Y a v.g (p true) (p false) h.bare_law h.combined_law h.one.joint e e' f
    hm.fst hm.snd h.first.measurable hy (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl)
    ((original T U a).S k v b u) (ResidualProject.project_std d w j) (ResidualProject.project_std d w i)
    ha hv.hg hs ?_ ?_
  · intro r
    refine Eq.trans ?_ (decide_read S p r)
    apply congrArg p
    exact decide_eq_decide.mpr Iff.rfl
  exact fun z c => Label.split h.first h.second a (c,z.1.1)

end Bundle
end Six.EntranceReal.Measured
