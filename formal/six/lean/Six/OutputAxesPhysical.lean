import Six.OutputAxes
import Six.OutputSecondBlocks

/-! The physical instance of the three receiver blocks. Its clean
interference law can be sampled by adding independent isotropic noise
to each of the two projections of a single interfering word. -/

noncomputable section
namespace Six.OutputSecond

open Letters.Channel GaussianInputs FrameLabel TerminalRows Comparison PilotCharge MeasureTheory ProbabilityTheory
open scoped Classical

variable {n : ℕ} (x y : Word n) {P Q : Space n →ₗ[ℝ] Space n}
    (d : Planes.Decomposition P Q) (w : ℝ) (j : Bool) (v : Reference)

local notation "X" => design d w (!j) x v
local notation "b" => EuclideanSpace.basisFun (Fin (PilotCharge.Design.dimK X)) ℝ
local notation "T" => activeSet x d w (!j) v
local notation "l" => dimL x d w (!j) v
local notation "r" => Fintype.card (parts d w (!j))
local notation "m" => dimA x d w (!j) v
local notation "A" => lowSet y d w j v
local notation "e" => terminalAxes y (design d w j y v)

def blocks : Blocks x y d w j v l r m where
  pilot := view x d w (!j) v
  rest i := (X).part (x.X i)
  low := lowChange x y d w j v
  high := highChange x y d w j v
  size := highChange_size x y d w j v
  energy := highChange_norm x y d w j v
  lowNormal := lowChange_normal x y d w j v
  highNormal := highChange_normal x y d w j v
  lowWord i := lowChange_apply x y d w j v (x.X i)
  highWord i := highChange_apply x y d w j v (x.X i)
  add := highChange_add x y d w j v
  smul := highChange_smul x y d w j v

def channels : Space n →ₗ[ℝ] Space r × Space m :=
  (X).part.prod ((project b T).comp (X).pilot)

local notation "H" => channels x d w j v

theorem channels_apply (z : Space n) :
    highChange x y d w j v (project e (A)ᶜ z) = (H) z :=
  highChange_apply x y d w j v z

theorem blocks_clean : (blocks x y d w j v).clean = (y.law 1).map H :=
  congrArg (Measure.map · (y.law 1)) (funext (channels_apply x y d w j v))

theorem channels_normal (t : ℝ) :
    MeasurePreserving H (normal n t) ((normal r t).prod (normal m t)) := by
  let f := terminalAxes x (design d w j x v)
  let L := lowSet x d w j v
  have hf : MeasurePreserving (highChange x x d w j v)
      (normal (Fintype.card ((L)ᶜ : Finset _)) t) ((normal r t).prod (normal m t)) :=
    ⟨(highChange x x d w j v).measurable,highChange_normal x x d w j v t⟩
  have hp := hf.comp (DirectSim.project_normal f Lᶜ t)
  have he : highChange x x d w j v ∘ project f Lᶜ = ⇑(H) :=
    funext (channels_apply x x d w j v)
  rw [he] at hp
  exact hp

private theorem pair_word {u k : ℕ} (R : Space n →ₗ[ℝ] Space u × Space k)
    (h : MeasurePreserving R (normal n 1) ((normal u 1).prod (normal k 1))) :
    MeasurePreserving (fun z : y.I × Space u × Space k => R (y.X z.1) + z.2)
      (y.p.dist.prod ((normal u 1).prod (normal k 1))) ((y.law 1).map R) := by
  have hm := R.continuous_of_finiteDimensional.measurable
  have hx : Measurable (fun z : y.I × Space u × Space k => R (y.X z.1) + z.2) :=
    ((measurable_of_finite (R ∘ y.X)).comp measurable_fst).add measurable_snd
  have hp := (MeasurePreserving.id y.p.dist).prod h
  have hy := Noisy.law_index y 1
  refine ⟨hx,?_⟩
  rw [← hp.map_eq,Measure.map_map hx hp.measurable,← hy.map_eq,Measure.map_map hm hy.measurable]
  congr 1
  funext z
  exact (map_add R (y.X z.1) z.2).symm

theorem clean_sample :
    MeasurePreserving (fun z : y.I × Space r × Space m => (H) (y.X z.1) + z.2)
      (y.p.dist.prod ((normal r 1).prod (normal m 1))) (blocks x y d w j v).clean := by
  rw [blocks_clean]
  exact pair_word y H (channels_normal x d w j v 1)

private theorem pair_draw {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {u k : ℕ} (R : Space n →ₗ[ℝ] Space u × Space k) {ρ : Measure (Space u × Space k)}
    {I : Ω → y.I} {B : Ω → Space u} {Z : Ω → Space k}
    (hp : MeasurePreserving (fun z : y.I × Space u × Space k => R (y.X z.1) + z.2)
      (y.p.dist.prod ((normal u 1).prod (normal k 1))) ρ)
    (h : MeasurePreserving (fun ω => (I ω,B ω,Z ω)) μ
      (y.p.dist.prod ((stdGaussian (Space u)).prod (stdGaussian (Space k))))) :
    MeasurePreserving (fun ω => R (y.X (I ω)) + (B ω,Z ω)) μ ρ := by
  have hn (a : ℕ) : normal a 1 = stdGaussian (Space a) := by simp [normal]
  rw [hn,hn] at hp
  exact hp.comp h

theorem clean_draw {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {I : Ω → y.I} {B : Ω → Space r} {Z : Ω → Space m}
    (h : MeasurePreserving (fun ω => (I ω,B ω,Z ω)) μ
      (y.p.dist.prod ((stdGaussian (Space r)).prod (stdGaussian (Space m))))) :
    MeasurePreserving (fun ω => (H) (y.X (I ω)) + (B ω,Z ω)) μ
      (blocks x y d w j v).clean :=
  pair_draw y H (I := I) (B := B) (Z := Z) (clean_sample x y d w j v) h

end Six.OutputSecond
