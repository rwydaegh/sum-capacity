import Six.OutputAxesEndpoint
import Six.OutputSecondAux
import Six.OutputSecondLabel

/-! The two senders use independent sample spaces. At zero amplitude
the only extra data in the shared observation are the independent
direct signal and the shared component of the interfering sample. -/

noncomputable section
namespace Six.OutputSecond

open Letters.Channel GaussianInputs MeasureTheory ProbabilityTheory InformationTheory Real
open scoped ENNReal

variable {Ω Ξ U W Z : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    [MeasurableSpace U] [MeasurableSpace W] [MeasurableSpace Z]
    (μ : Measure Ω) (ν : Measure Ξ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {r b m : ℕ} {a g : ℝ} {K : Ξ → U} {C : Ω → W} {N : Ξ → Z}
    {V : Ξ → Space r} {O : Ω → Space r} {M : U × Z → Space b}

local notation "P" => Measure.prod ν μ
local notation "S" => (fun z : Ξ × Ω => ((K (Prod.fst z),C (Prod.snd z)),N (Prod.fst z)))

private theorem same_side {T R : Type} [MeasurableSpace T] [MeasurableSpace R]
    {A : Ω → T} {B : Ω → R} {X : Ω → Space b} {f : T → R} {g : R → T}
    (ha : Measurable A) (hb : Measurable B) (hx : Measurable X)
    (hf : Measurable f) (hg : Measurable g) (h₁ : f ∘ A = B) (h₂ : g ∘ B = A) :
    sideH μ A X 1 = sideH μ B X 1 := by
  have hp := givenD_shrink μ (normal b 1) ha hx hf
  have hq := givenD_shrink μ (normal b 1) hb hx hg
  rw [h₁] at hp
  rw [h₂] at hq
  rw [sideH,sideH,le_antisymm hq hp]

private theorem sideH_ignore {X : Ω → Space b}
    (hk : Measurable K) (hc : Measurable C) (hn : Measurable N) (hx : Measurable X) :
    sideH P S (X ∘ Prod.snd) 1 = sideH μ C X 1 := by
  let f := fun z : (U × W) × Z => ((z.1.1,z.2),z.1.2)
  let g := fun z : (U × Z) × W => ((z.1.1,z.2),z.1.2)
  have hf : Measurable f := (measurable_fst.fst.prodMk measurable_snd).prodMk measurable_fst.snd
  have hg : Measurable g := (measurable_fst.fst.prodMk measurable_snd).prodMk measurable_fst.snd
  have hs : Measurable S := ((hk.comp measurable_fst).prodMk
    (hc.comp measurable_snd)).prodMk (hn.comp measurable_fst)
  let J := fun z => (K z,N z)
  have ht : Measurable (fun z : Ξ × Ω => (J z.1,C z.2)) :=
    ((hk.prodMk hn).comp measurable_fst).prodMk (hc.comp measurable_snd)
  have h₀ : Measurable J := hk.prodMk hn
  have hx' : Measurable (X ∘ (@Prod.snd Ξ Ω)) := hx.comp measurable_snd
  rw [same_side P hs ht hx' hf hg rfl rfl,sideH_aux μ ν 1 hc hx h₀]

variable (F : Space r ≃ᵐ Space b × Space m)

local notation "D" => (fun z : Ξ × Ω => V (Prod.fst z) + a • O (Prod.snd z))
local notation "E" => (Prod.snd ∘ F ∘ D)
local notation "X" => (Prod.fst ∘ F ∘ O)
local notation "J" => (Prod.snd ∘ F ∘ O)
local notation "T" => (fun z : Ξ × Ω => (S z,E z))
local notation "Y" => (fun z : Ξ × Ω => X (Prod.snd z) + a⁻¹ • (Prod.fst (F (V (Prod.fst z))) - M (K (Prod.fst z),N (Prod.fst z))))

private theorem zero_finite (hv : Measurable V) (ho : Measurable O)
    (hk : Measurable K) (hc : Measurable C) (hn : Measurable N)
    (hadd : ∀ z z', F (z+z') = F z + F z') (hsmul : ∀ z, F (a • z) = a • F z)
    (hf : conditionalKL μ X (fun ω => (C ω,J ω)) 1 ≠ ∞) :
    conditionalKL P (X ∘ Prod.snd) T 1 ≠ ∞ := by
  let L := fun ω => (C ω,J ω)
  let A := fun z : Ξ × Ω => (z.1,L z.2)
  let B := fun z : Ξ × W × Space m =>
    (((K z.1,z.2.1),N z.1),(F (V z.1)).2 + a • z.2.2)
  have hl : Measurable L := hc.prodMk (F.measurable.comp ho).snd
  have hx : Measurable X := (F.measurable.comp ho).fst
  have ha : Measurable A := measurable_fst.prodMk (hl.comp measurable_snd)
  have hb : Measurable B := (((hk.comp measurable_fst).prodMk measurable_snd.fst).prodMk
    (hn.comp measurable_fst)).prodMk
      (((F.measurable.comp hv).snd.comp measurable_fst).add (measurable_snd.snd.const_smul a))
  have he : T = B ∘ A := by
    funext z
    refine Prod.ext rfl ?_
    change (F (V z.1 + a • O z.2)).2 = (F (V z.1)).2 + a • (F (O z.2)).2
    rw [hadd,hsmul,Prod.snd_add,Prod.smul_snd]
  have hh : givenD μ L X (normal b 1) ≠ ∞ :=
    (flip_given μ (normal b 1) hl hx).trans_ne hf
  have hp := ne_top_of_le_ne_top ((givenD_aux μ ν (normal b 1) hl hx).trans_ne hh)
    (givenD_shrink P _ ha (hx.comp measurable_snd) hb)
  rw [he]
  exact (flip_given P (normal b 1) (hb.comp ha) (hx.comp measurable_snd)).symm.trans_ne hp

theorem sideH_endpoint_prod (hg : 0 < g) (ha : a^2 = g)
    (hv : Measurable V) (ho : Measurable O) (hk : Measurable K)
    (hc : Measurable C) (hn : Measurable N) (hm : Measurable M)
    (hv' : MemLp V 2 ν) (ho' : MemLp O 2 μ)
    (hm' : MemLp (fun z => M (K z,N z)) 2 ν)
    (hr : r = b + m) (hp : ∀ z, ‖(F z).1‖^2 + ‖(F z).2‖^2 = ‖z‖^2)
    (hf : ∀ t, (normal r t).map F = (normal b t).prod (normal m t))
    (hadd : ∀ z z', F (z+z') = F z + F z') (hsmul : ∀ z, F (a • z) = a • F z)
    (hi : givenD μ C O (normal r 1) ≠ ∞) :
    conditionalKL P Y T 1 ≠ ∞ ∧ conditionalKL P (X ∘ Prod.snd) T 1 ≠ ∞ ∧
      givenD P (fun z => (S z,X z.2)) E (normal m g) ≠ ∞ ∧
      sideH P S D g = b * log g + sideH μ C X 1 + sideH P (fun z => (S z,X z.2)) E g +
        (conditionalH P Y T 1 - conditionalH P (X ∘ Prod.snd) T 1) := by
  have h₀ := (sideH_split μ F hc ho ho' hr hp (hf 1) hi).2.2.2.1
  have h₁ := zero_finite μ ν F hv ho hk hc hn hadd hsmul h₀
  let R := fun z : Ξ × W => ((K z.1,z.2),N z.1)
  have hR : Measurable R :=
    ((hk.comp measurable_fst).prodMk measurable_snd).prodMk (hn.comp measurable_fst)
  obtain ⟨hd,hf'⟩ := finite_sum μ ν hg ha hc ho hv hR ho' hv' hi
  let L := fun z : (U × W) × Z => M (z.1.1,z.2)
  have hl : Measurable L := hm.comp (measurable_fst.fst.prodMk measurable_snd)
  have hl' : MemLp (L ∘ S) 2 P := hm'.comp_fst μ
  have hs : Measurable S := hR.comp (measurable_fst.prodMk (hc.comp measurable_snd))
  obtain ⟨hy,_,he,hh⟩ := sideH_endpoint P F hg ha hs (hv.comp measurable_fst)
    (ho.comp measurable_snd) hl hd hl' hr hp (hf g) hadd hsmul hf' h₁
  have hx : Measurable X := (F.measurable.comp ho).fst
  have h₂ := sideH_ignore μ ν hk hc hn hx
  refine ⟨hy,h₁,he,?_⟩
  rw [← h₂]
  exact hh

end Six.OutputSecond
