import Six.OutputAxesEntropy

/-! Subtract the known mean, divide by the signed gain, then put the
residual amplitude at zero. The change in conditional entropy is kept
explicit for the estimate along the amplitude path. -/

noncomputable section
namespace Six.OutputSecond

open Letters.Channel GaussianInputs MeasureTheory ProbabilityTheory InformationTheory Real
open scoped ENNReal

variable {Ω U : Type} [MeasurableSpace Ω] [MeasurableSpace U] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {S : Ω → U} {r b m : ℕ} {a g : ℝ}

theorem sideH_exchange {E : Ω → Space m} {X : Ω → Space b}
    (hs : Measurable S) (he : Measurable E) (hx : Measurable X)
    (hf : givenD μ S E (normal m g) ≠ ∞)
    (hk : conditionalKL μ X (fun ω => (S ω,E ω)) 1 ≠ ∞) :
    givenD μ S X (normal b 1) ≠ ∞ ∧
      givenD μ (fun ω => (S ω,X ω)) E (normal m g) ≠ ∞ ∧
      sideH μ S E g + conditionalH μ X (fun ω => (S ω,E ω)) 1 =
        sideH μ S X 1 + sideH μ (fun ω => (S ω,X ω)) E g := by
  have hh : givenD μ S E (normal m g) + conditionalKL μ X (fun ω => (S ω,E ω)) 1 =
      givenD μ S X (normal b 1) + givenD μ (fun ω => (S ω,X ω)) E (normal m g) := by
    have h := exchange μ (normal m g) (normal b 1) hs he hx
    rw [flip_given μ (normal b 1) (hs.prodMk he) hx] at h
    exact h
  obtain ⟨h₁,h₂⟩ := ENNReal.add_ne_top.mp (hh.symm.trans_ne (ENNReal.add_ne_top.mpr ⟨hf,hk⟩))
  have hr := congrArg ENNReal.toReal hh
  rw [ENNReal.toReal_add hf hk,ENNReal.toReal_add h₁ h₂] at hr
  refine ⟨h₁,h₂,?_⟩
  unfold sideH conditionalH
  linarith only [hr]

variable (F : Space r ≃ᵐ Space b × Space m) {V O : Ω → Space r} {M : U → Space b}

local notation "D" => (fun ω => V ω + a • O ω)
local notation "E" => (Prod.snd ∘ F ∘ D)
local notation "X" => (Prod.fst ∘ F ∘ O)
local notation "T" => (fun ω => (S ω,E ω))
local notation "Y" => (fun ω => X ω + a⁻¹ • (Prod.fst (F (V ω)) - M (S ω)))

theorem sideH_endpoint (hg : 0 < g) (ha : a^2 = g) (hs : Measurable S)
    (hv : Measurable V) (ho : Measurable O) (hm : Measurable M)
    (hi : MemLp D 2 μ) (hm' : MemLp (M ∘ S) 2 μ)
    (hr : r = b + m) (hn : ∀ z, ‖(F z).1‖^2 + ‖(F z).2‖^2 = ‖z‖^2)
    (hf : (normal r g).map F = (normal b g).prod (normal m g))
    (hadd : ∀ z z', F (z+z') = F z + F z') (hsmul : ∀ z, F (a • z) = a • F z)
    (hk : givenD μ S D (normal r g) ≠ ∞) (h₀ : conditionalKL μ X T 1 ≠ ∞) :
    conditionalKL μ Y T 1 ≠ ∞ ∧ givenD μ S X (normal b 1) ≠ ∞ ∧
      givenD μ (fun ω => (S ω,X ω)) E (normal m g) ≠ ∞ ∧
      sideH μ S D g = b * log g + sideH μ S X 1 + sideH μ (fun ω => (S ω,X ω)) E g +
        (conditionalH μ Y T 1 - conditionalH μ X T 1) := by
  have hd : Measurable D := hv.add (ho.const_smul a)
  have he : Measurable E := (F.measurable.comp hd).snd
  have hx : Measurable X := (F.measurable.comp ho).fst
  have hy : Measurable Y :=
    hx.add ((((F.measurable.comp hv).fst).sub (hm.comp hs)).const_smul a⁻¹)
  let Δ := fun z : U × Space m => -M z.1
  have hΔ : Measurable Δ := (hm.comp measurable_fst).neg
  have hΔ' : MemLp (Δ ∘ T) 2 μ := hm'.neg
  have ha₀ : a ≠ 0 := by
    intro h
    rw [h,zero_pow (by decide : 2 ≠ 0)] at ha
    exact hg.ne ha
  have hid (ω : Ω) : (F (D ω)).1 + Δ (T ω) = a • Y ω := by
    change (F (V ω + a • O ω)).1 + -M (S ω) =
      a • ((F (O ω)).1 + a⁻¹ • ((F (V ω)).1 - M (S ω)))
    rw [hadd,hsmul,smul_add,smul_inv_smul₀ ha₀,Prod.fst_add,Prod.smul_fst]
    abel
  obtain ⟨he₀,h₁,h⟩ := sideH_shift μ F hg ha hs hd hi hr hn hf hk hy hΔ hΔ' hid
  obtain ⟨hx₀,hx₁,heq⟩ := sideH_exchange μ hs he hx he₀ h₀
  exact ⟨h₁,hx₀,hx₁,by linarith only [h,heq]⟩

end Six.OutputSecond
