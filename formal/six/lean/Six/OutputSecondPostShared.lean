import Six.OutputSecondTable
import Six.OutputSecondAux
import Six.EntranceRealGather

/-! Conditional entropy of the signed shared observation when both
pilot values and their two finite labels have been disclosed. -/

noncomputable section
namespace Six.OutputSecond
open Letters Letters.Channel MeasureTheory ProbabilityTheory InformationTheory Comparison
  PilotCharge ResidualPair EntranceReal.Pilots GaussianInputs
open scoped ENNReal ProbabilityTheory

variable {n m : ℕ} (x y : Word n) (k : Constants)
    (F : Design x) (G : Design y)
    (s : Labels x k F) (t : Labels y k G)
    (hs : Measurable (fun z => (s z).weight.prob))
    (ht : Measurable (fun z => (t z).weight.prob))

def groupTags : Tag x F × Tag y G ≃ᵐ Side x y F G :=
  ⟨⟨gather x y F G,fun z => ((z.1.1,z.2.1),(z.1.2,z.2.2)),fun _ => rfl,fun _ => rfl⟩,
    (measurable_fst.fst.prodMk measurable_snd.fst).prodMk
      (measurable_fst.snd.prodMk measurable_snd.snd),
    (measurable_fst.fst.prodMk measurable_snd.fst).prodMk
      (measurable_fst.snd.prodMk measurable_snd.snd)⟩

def sharedWord (V : Fin F.count → Space m) (W : Fin G.count → Space m) (a : ℝ)
    (z : Side x y F G) :=
  (word ((s z.1.1).post z.2.1) V).join (word ((t z.1.2).post z.2.2) W) a

variable (E : Finset (Fin F.dimV)) (R : Finset (Fin G.dimV))
    (h : Fin m ≃ ↥E) (h' : Fin m ≃ ↥R) (a : ℝ)
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {S : Ω → Tag x F × Tag y G} {X : Ω → Space m}
    {D : Side x y F G → Space m} {g : ℝ}

local notation "V" => (fun i => ResidualProject.read F.basis E h (F.symbol i))
local notation "W" => (fun i => ResidualProject.read G.basis R h' (G.symbol i))
local notation "p" => sharedWord x y k F G s t V W a
local notation "L" => (gather x y F G ∘ S)
local notation "J" => joint x y k F G s t hs ht

theorem shared_posterior (hg : 0 < g) (hx : Measurable X) (hd : Measurable D)
    (hx' : MemLp X 2 μ) (hd' : MemLp (D ∘ L) 2 μ)
    (hk : givenD μ S X (normal m g) ≠ ∞)
    (hu : MeasurePreserving S μ ((tagLaw x k F s hs).prod (tagLaw y k G t ht)))
    (hpost : ∀ᵐ z ∂μ.map L,
      condDistrib (fun ω => X ω + D (L ω)) L μ z = ((p) z).law g) :
    sideH μ S X g =
      ∫ z, sharedReading x y k F G s t E R h h' a g z ∂(law x k F).prod (law y k G) := by
  have hl : MeasurePreserving L μ J := (gather_law x y k F G s t hs ht).comp hu
  have h₀ : givenD μ L X (normal m g) ≠ ∞ :=
    ne_top_of_le_ne_top hk (givenD_shrink μ _ hu.measurable hx (groupTags x y F G).measurable)
  have hf : conditionalKL μ X L g ≠ ∞ :=
    (flip_given μ (normal m g) hl.measurable hx).symm.trans_ne h₀
  have he := conditionalH_translate hg hg hl.measurable hx hd hx' hd' hf
  have hf' := conditionalKL_translate_finite hg hg hl.measurable hx hd hx' hd' hf
  obtain ⟨hi,hj⟩ := posterior_entropy μ p hg hg hl.measurable
    (hx.add (hd.comp hl.measurable)) (hx'.add hd') hf' hpost
  rw [hl.map_eq] at hi hj
  rw [sideH_reorder μ g hu.measurable hx (groupTags x y F G)]
  change sideH μ L X g = _
  rw [sideH_eq μ g hl.measurable hx,← he]
  exact hj.trans (EntranceReal.Pilots.average x y k F G s t hs ht _ hi)

end Six.OutputSecond
