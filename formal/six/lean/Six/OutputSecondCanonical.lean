import Six.OutputSecondData
import Six.OutputSecondExperiment
import Six.OutputSecondObservation
import Six.OutputAxesInfo
import Six.OutputAxesPhysical

/-! The selected table gives the price of the first label, with the
pilot returned to its original normalization. The other sender has
the marginal of its actual clean output on the high coordinates. -/

noncomputable section
namespace Six.OutputSecond
open Letters.Channel GaussianInputs FrameLabel TerminalRows Comparison FrameClean PilotCharge
  MeasureTheory InformationTheory PhasePrice Real ProbabilityTheory
open scoped ENNReal Classical

section Abstract

variable {n : ℕ} (x : Word n) (k : Constants) (d : Design x) (s : Labels x k d)
    (hw : Measurable (fun y => (s y).weight.prob)) (hp : Measurable (fun y a => ((s y).post a).prob))
    {κ : Type} [Fintype κ] [DecidableEq κ]
    (e : OrthonormalBasis κ ℝ (Space d.dimK)) (A : Finset κ)
    (hθ : 0 < k.θ)

local notation "l" => Fintype.card (Aᶜ : Finset κ)
local notation "J" => pilotOrder x k d e A hθ
local notation "V" => (fun i => d.part (x.X i))
local notation "L" => (fun i => project e Aᶜ (d.pilot (x.X i)))
local notation "X" => (fun i => project e A (d.pilot (x.X i)))
local notation "ν" => Measure.prod x.p.dist (normal l k.θ)
local notation "ρ" => tableLaw x k d s hw hp
local notation "Φ" => Direct x d

variable {Ω U : Type} [MeasurableSpace Ω] [MeasurableSpace U] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {C : Ω → U} {O : Ω → Space d.dimV}

private theorem direct_pilot (a q : ℝ) (hc : Measurable C) (ho : Measurable O)
    (hinfo : HeatShift.conditionalInfo ρ (fun z => (J) z.1.1) (fun z => d.symbol z.2)
      (fun z => z.1.2) = ENNReal.ofReal ((∫ y, inputInfo x k d s y ∂law x k d)/2)) :
    freshH ((μ).prod ν) (fun z => L z.2.1 + z.2.2) (C ∘ Prod.fst)
      (fun z => X z.2.1) (fun z => V z.2.1 + a • O z.1) k.θ q ≤
      sideH ((ρ).prod μ) (fun z => ((z.1.1.1,C z.2),z.1.1.2))
        (fun z => d.symbol z.1.2 + a • O z.2) q + ∫ y, inputInfo x k d s y ∂law x k d := by
  let f := ((J).prodCongr (MeasurableEquiv.refl U)).prodCongr
    (MeasurableEquiv.refl (LabelIndex x d))
  have hs : Measurable (fun z : Φ × Ω => ((z.1.1.1,C z.2),z.1.1.2)) :=
    (measurable_fst.fst.fst.prodMk (hc.comp measurable_snd)).prodMk measurable_fst.fst.snd
  have hd : Measurable (fun z : Φ × Ω => d.symbol z.1.2 + a • O z.2) :=
    ((measurable_of_finite d.symbol).comp measurable_fst.snd).add
      ((ho.comp measurable_snd).const_smul a)
  rw [sideH_reorder ((ρ).prod μ) q hs hd f]
  exact fresh_table x k d s hw hp e A hθ μ a q hc ho hinfo

end Abstract

section Joint

variable {n : ℕ} (x : Word n) {κ : Type} [Fintype κ] [DecidableEq κ]
    (e : OrthonormalBasis κ ℝ (Space n)) (A : Finset κ)
    {V : Type} [MeasurableSpace V]
    (H : Space (Fintype.card (Aᶜ : Finset κ)) ≃ᵐ V)

private theorem projected_map :
    ((projected x e A).law 1).map H = (x.law 1).map (fun z => H (project e Aᶜ z)) := by
  rw [← projected_law,clean_joint,
    Measure.fst_map_prodMk (project e Aᶜ).continuous_of_finiteDimensional.measurable
      (project e A).continuous_of_finiteDimensional.measurable,
    Measure.map_map H.measurable (project e Aᶜ).continuous_of_finiteDimensional.measurable]
  rfl

end Joint

variable {n : ℕ} {x y : Word n} {P Q : Space n →ₗ[ℝ] Space n}
    {d : Planes.Decomposition P Q} {w : ℝ} {j : Bool} {v : Reference} {k : Constants}
    {t : Scales k v}
    (T : Table t x d w (!j))
    {Ω U : Type} [MeasurableSpace Ω] [MeasurableSpace U]
    (μ : Measure Ω) [IsProbabilityMeasure μ]

local notation "F" => design d w (!j) x v
local notation "G" => design d w j y v
local notation "A" => activeSet x d w (!j) v
local notation "e" => EuclideanSpace.basisFun (Fin (PilotCharge.Design.dimK F)) ℝ
local notation "l" => dimL x d w (!j) v
local notation "m" => dimA x d w (!j) v
local notation "r" => Fintype.card (parts d w (!j))
local notation "b" => blocks x y d w j v
local notation "ν" => Measure.prod x.p.dist (normal l k.θ)
local notation "ρ" => tableLaw x k F T.s T.hw T.hp
local notation "Φ" => Direct x F
local notation "J" => pilotOrder x k F e A t.θ_pos
local notation "E" => terminalAxes y G
local notation "L" => lowSet y d w j v

variable {C : Ω → U}
    {O : Ω → Space (Fintype.card (parts d w (!j))) × Space (dimA x d w (!j) v)}

set_option maxHeartbeats 160000 in
theorem physical_pilot (y : Word n) (a : ℝ) (hc : Measurable C) (ho : Measurable O) :
    restEntropy («r» := r) («m» := m) («l» := l) (blocks x y d w j v) μ ν k a Prod.fst Prod.snd O C ≤
      sideH ((ρ).prod μ) (fun z => ((z.1.1.1,C z.2),z.1.1.2))
        (fun z => (show Space r from (F).symbol z.1.2) + a • (O z.2).1) v.g + T.info := by
  have hinfo := label_info T J
  have hc' : Measurable (fun z => (show Space (F).dimV from (O z).1)) := ho.fst
  have hh := direct_pilot x k F T.s T.hw T.hp e A t.θ_pos μ a v.g hc hc' hinfo
  exact hh

omit [IsProbabilityMeasure μ] in
theorem physical_marginal (ho : MeasurePreserving O μ (Arrangement.clean («l» := l) («r» := r) («m» := m) b)) :
    ((projected y E L).law 1).map (highChange x y d w j v) = μ.map O := by
  rw [ho.map_eq]
  exact projected_map y E L (highChange x y d w j v)

theorem physical_entropy (y : Word n) (d : Planes.Decomposition P Q)
    (w : ℝ) (j : Bool) (v : Reference) :
    (projected y (terminalAxes y (design d w j y v)) (lowSet y d w j v)).H 1 =
      cleanHigh y d w j v := by
  simp only [cleanHigh, Heat.H, Word.H, projected, Space, finrank_euclideanSpace_fin]

end Six.OutputSecond

