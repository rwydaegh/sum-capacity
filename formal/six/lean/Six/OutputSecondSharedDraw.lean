import Six.OutputSecondDraw
import Six.OutputSecondTable
import Six.EntranceRealGather

/-! Gathering the two pilot tables in the shared observation.
Only the noise from the second sender is retained, with the original
sign of the channel coefficient. -/

noncomputable section
namespace Six.OutputSecond
open Letters Letters.Channel Letters.Entropy
  MeasureTheory ProbabilityTheory InformationTheory Comparison
  PilotCharge ResidualPair EntranceReal.Pilots GaussianInputs
open scoped ENNReal ProbabilityTheory

variable {n m : ℕ} (x y : Word n) (k : Constants)
    (F : Design x) (G : Design y)
    (s : Labels x k F) (t : Labels y k G)
    (hs : Measurable (fun z => (s z).weight.prob))
    (ht : Measurable (fun z => (t z).weight.prob))
    (hp : Measurable (fun z i => ((s z).post i).prob))
    (hq : Measurable (fun z i => ((t z).post i).prob))
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {L : Ω → Tag y G} {I : Ω → Fin G.count} {Z : Ω → Space G.dimV}
    {a g : ℝ} {D : Space G.dimV → Space m}

local notation "ρ" => tableLaw x k F s hs hp
local notation "ν" => tableLaw y k G t ht hq
local notation "P" => Measure.prod ρ μ
local notation "Φ" => Direct x F
local notation "S" => (fun z : Φ × Ω => (Prod.fst (Prod.fst z),L (Prod.snd z)))
local notation "J" => (fun z : Φ × Ω => (Prod.snd (Prod.fst z),I (Prod.snd z)))
local notation "W" => (fun z : Φ × Ω => a • D (Z (Prod.snd z)))
local notation "T" => (gather x y F G ∘ S)

def letterClasses := coarse x y k F G s t hs ht ∅ (fun _ => 0) hp hq

local notation "K" => letterClasses x y k F G s t hs ht hp hq

theorem shared_draw
    (hj : MeasurePreserving (fun z => ((L z,I z),Z z)) μ
      ((ν).prod (stdGaussian (Space G.dimV))))
    (hd : MeasurePreserving D (stdGaussian (Space G.dimV)) (stdGaussian (Space m)))
    (ha : a^2 = g) :
    MeasurePreserving S P ((tagLaw x k F s hs).prod (tagLaw y k G t ht)) ∧
    MeasurePreserving (fun z => ((T z,J z),W z)) P
      ((((P).map T) ⊗ₘ (K).posterior).prod (normal m g)) := by
  have hn := GaussianInputs.scale (n := m) a (show (0:ℝ) ≤ 1 by norm_num)
  rw [ha,mul_one,show normal m 1 = stdGaussian (Space m) by simp [normal]] at hn
  have hu := ((measurePreserving_prodAssoc ρ ν (stdGaussian (Space G.dimV))).symm
    MeasurableEquiv.prodAssoc).comp ((MeasurePreserving.id ρ).prod hj)
  have hf : MeasurePreserving Prod.fst ρ (tagLaw x k F s hs) :=
    ⟨measurable_fst,Measure.fst_compProd _ _⟩
  have hh : MeasurePreserving Prod.fst ν (tagLaw y k G t ht) :=
    ⟨measurable_fst,Measure.fst_compProd _ _⟩
  have hl : MeasurePreserving S P ((tagLaw x k F s hs).prod (tagLaw y k G t ht)) :=
    (hf.prod hh).comp (measurePreserving_fst.comp hu)
  have he : MeasurePreserving T P (joint x y k F G s t hs ht) :=
    (gather_law x y k F G s t hs ht).comp hl
  refine ⟨hl,?_⟩
  rw [he.map_eq]
  have hg := gather_symbols x y k F G s t hs ht hp hq ∅ (fun _ => 0)
  exact (hg.prod (hn.comp hd)).comp hu

end Six.OutputSecond
