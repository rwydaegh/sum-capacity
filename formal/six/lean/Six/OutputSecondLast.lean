import Six.OutputSecondAux
import Six.OutputSecondReindex

/-! At zero amplitude the shared reading is a function of the clean
complement and the independent sender. Disclose the second label,
then forget the other conditioning variables. -/

noncomputable section
namespace Six.OutputSecond
open Letters.Channel GaussianInputs MeasureTheory ProbabilityTheory InformationTheory HeatShift
open scoped ENNReal

variable {Ω Ξ U V W D A : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    [MeasurableSpace U] [MeasurableSpace V] [MeasurableSpace W]
    [MeasurableSpace D] [MeasurableSpace A] (μ : Measure Ω) (ν : Measure Ξ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem givenD_comp (Q : Measure V) {L : Ω → U} {X : Ω → V}
    (hl : Measurable L) (hx : Measurable X)
    {f : Ξ → Ω} (hf : MeasurePreserving f ν μ) :
    givenD μ L X Q = givenD ν (L ∘ f) (X ∘ f) Q := by
  have hL := Measure.map_map hl hf.measurable (μ := ν)
  have hX := Measure.map_map (hl.prodMk hx) hf.measurable (μ := ν)
  rw [hf.map_eq] at hL hX
  rw [givenD,givenD,hL,hX]
  rfl

variable {K : Ω → U} {L : Ξ → V} {R : Ξ → W}
    [StandardBorelSpace D] [Nonempty D] {N : Ξ → D}
    {m : ℕ} {F : W × Ω → Space m} {E : Ω × Ξ → Space m}
    {S : Ω × Ξ → A}

theorem shared_disclosure (q : ℝ)
    (hk : Measurable K) (hl : Measurable L) (hr : Measurable R) (hn : Measurable N)
    (hf : Measurable F) (he : ∀ z, E z = F (R z.2,z.1))
    (hs : Measurable S) {select : A → V × U} (ht : Measurable select)
    (hselect : ∀ z, select (S z) = (L z.2,K z.1))
    (hj : givenD (μ.prod ν) S E (normal m q) ≠ ∞)
    (hi : conditionalInfo ν L R N ≠ ∞) :
    givenD (μ.prod ν) (fun z => (K z.1,N z.2)) E (normal m q) ≠ ∞ ∧
    sideH (μ.prod ν) S E q ≤
      sideH (μ.prod ν) (fun z => (K z.1,N z.2)) E q + 2 * (conditionalInfo ν L R N).toReal := by
  let Q := normal m q
  let Y := fun z : Ξ × Ω => F (R z.1,z.2)
  let T := fun z : Ξ × Ω => (L z.1,K z.2)
  let J := fun z : Ξ × Ω => (T z,N z.1)
  have hy : Measurable Y := hf.comp ((hr.comp measurable_fst).prodMk measurable_snd)
  have ht' : Measurable T := (hl.comp measurable_fst).prodMk (hk.comp measurable_snd)
  have hz : Measurable (N ∘ (@Prod.fst Ξ Ω)) := hn.comp measurable_fst
  have hY : E ∘ Prod.swap = Y := funext fun _ => he _
  have hE : Measurable E := by
    rw [funext he]
    exact hf.comp ((hr.comp measurable_snd).prodMk measurable_fst)
  have haux := givenD_shrink (μ.prod ν) Q hs hE ht
  rw [givenD_comp (μ.prod ν) (ν.prod μ) Q (ht.comp hs) hE Measure.measurePreserving_swap,
    hY,show (select ∘ S) ∘ Prod.swap = T from funext fun _ => hselect _] at haux
  have hI : givenD (ν.prod μ) J Y Q ≤ givenD (μ.prod ν) S E Q + conditionalInfo ν L R N := by
    have hh : givenD (ν.prod μ) J Y Q =
        givenD (ν.prod μ) T Y Q + conditionalInfo (ν.prod μ) T Y (N ∘ Prod.fst) :=
      information_chain (ν.prod μ) Q ht' hy hz
    exact hh.trans_le (add_le_add haux (NoisyDisclosure.second_disclosure ν μ hl hn hr hk hf))
  have hg : Measurable (fun z : (V × U) × D => (z.1.2,z.2)) :=
    measurable_fst.snd.prodMk measurable_snd
  have h₀ : givenD (μ.prod ν) (fun z => (K z.1,N z.2)) E Q ≤
      givenD (μ.prod ν) S E Q + conditionalInfo ν L R N := by
    have hKN : Measurable (fun z : Ω × Ξ => (K z.1,N z.2)) :=
      (hk.comp measurable_fst).prodMk (hn.comp measurable_snd)
    rw [givenD_comp (μ.prod ν) (ν.prod μ) Q hKN hE Measure.measurePreserving_swap,hY]
    exact (givenD_shrink (ν.prod μ) Q (ht'.prodMk hz) hy hg).trans hI
  refine ⟨ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hj,hi⟩) h₀,?_⟩
  have h₁ := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hj,hi⟩) h₀
  rw [ENNReal.toReal_add hj hi] at h₁
  unfold Q at h₁
  rw [sideH,sideH]
  linarith only [h₁]

end Six.OutputSecond

namespace Six.OutputSecond
open Letters.Channel GaussianInputs MeasureTheory ProbabilityTheory InformationTheory HeatShift
open scoped ENNReal

variable {Ω Ξ U V A D W : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    [MeasurableSpace U] [MeasurableSpace V] [MeasurableSpace A] [MeasurableSpace D]
    [MeasurableSpace W] [StandardBorelSpace U] [Nonempty U] [StandardBorelSpace D] [Nonempty D]
    (μ : Measure Ω) (ν : Measure Ξ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {C : Ω → U} {O : Ω → V} {N : Ω → D} {K : Ξ → A}
    {b m n r : ℕ} (x : Word n) (J : Space n ≃ᵐ V)
    (F G : V ≃ᵐ Space b × Space m)
    {T : Space m × Ξ → Space r} {S : Ξ × Ω → W} {E : Ξ × Ω → Space r}
    {select : W → (U × Space b) × A} {q : ℝ}

local notation "CN" => (fun z => (C z,N z))
local notation "X" => (Prod.fst ∘ F ∘ O)
local notation "Y" => (Prod.snd ∘ F ∘ O)
local notation "X₀" => (Prod.fst ∘ G ∘ O)
local notation "Y₀" => (Prod.snd ∘ G ∘ O)
local notation "P" => Measure.prod ν μ

theorem last_price (hc : Measurable C) (ho : Measurable O) (hn : Measurable N)
    (hj : (x.law 1).map J = μ.map O) (hs : n = b+m)
    (hnf : ∀ z, ‖(F (J z)).1‖^2 + ‖(F (J z)).2‖^2 = ‖z‖^2)
    (hng : ∀ z, ‖(G (J z)).1‖^2 + ‖(G (J z)).2‖^2 = ‖z‖^2)
    (hf : ((normal n 1).map J).map F = (normal b 1).prod (normal m 1))
    (hg : ((normal n 1).map J).map G = (normal b 1).prod (normal m 1))
    (hi : mi μ O CN ≠ ∞)
    (hk : Measurable K) (hT : Measurable T) (he : ∀ z, E z = T (Y z.2,z.1))
    (hS : Measurable S) (ht : Measurable select)
    (hselect : ∀ z, select (S z) = ((C z.2,X z.2),K z.1))
    (hE : givenD P S E (normal r q) ≠ ∞) :
    mi μ O C ≠ ∞ ∧ MemLp X 2 μ ∧ conditionalKL μ X CN 1 ≠ ∞ ∧
    MemLp Y₀ 2 μ ∧ conditionalKL μ Y₀ (fun z => (CN z,X₀ z)) 1 ≠ ∞ ∧
    givenD P (fun z => (K z.1,N z.2)) E (normal r q) ≠ ∞ ∧
    2 * (mi μ O C).toReal + sideH μ C X 1 + sideH P S E q ≤
      x.H 1 - conditionalH μ Y₀ (fun z => (CN z,X₀ z)) 1 +
        (conditionalH μ X CN 1 - conditionalH μ X₀ CN 1) +
        sideH P (fun z => (K z.1,N z.2)) E q := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := joint_price μ x J F G hc ho hn hj hs hnf hng hf hg hi
  have hx : Measurable X := (F.measurable.comp ho).fst
  have hy : Measurable Y := (F.measurable.comp ho).snd
  obtain ⟨hh,h⟩ := shared_disclosure ν μ q hk (hc.prodMk hx) hy hn hT he hS ht hselect hE h₂
  exact ⟨h₁,h₃,h₄,h₅,h₆,hh,by linarith only [h,h₇]⟩

end Six.OutputSecond
