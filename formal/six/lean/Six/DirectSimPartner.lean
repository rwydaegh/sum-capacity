import Six.DirectSimTopup

/-! A Gaussian residual independent of the retained reading restores
exactly heat t on each high axis. Only the common high axes receive a
contribution from this residual. The weak increment stays independent. -/
noncomputable section
namespace Six.DirectSim

open MeasureTheory ProbabilityTheory Letters.Channel GaussianInputs
  Comparison FrameLabel Frames TerminalRows HeatBlocks HighShared PilotCharge
open scoped Classical

section Keep

variable {A B C D : Type} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    [MeasurableSpace D] {α : Measure A} [IsProbabilityMeasure α] (β : Measure B)
    [IsProbabilityMeasure β] {γ : Measure C} [IsProbabilityMeasure γ]
    (δ : Measure D) [IsProbabilityMeasure δ] {ρ : Measure C} {f : A × C → C}

private theorem keep_weak (hf : MeasurePreserving f (α.prod γ) ρ) :
    MeasurePreserving (fun z : A × (B × C) × D => (z.2.1.1,f (z.1,z.2.1.2)))
      (α.prod ((β.prod γ).prod δ)) (β.prod ρ) := by
  have hp : MeasurePreserving Prod.fst ((β.prod γ).prod δ) (β.prod γ) :=
    ⟨measurable_fst, Measure.fst_prod⟩
  have hr := ((measurePreserving_prodAssoc α β γ).symm MeasurableEquiv.prodAssoc).comp
    ((MeasurePreserving.id α).prod hp)
  have he := (measurePreserving_prodAssoc β α γ).comp
    ((Measure.measurePreserving_swap.prod (MeasurePreserving.id γ)).comp hr)
  exact ((MeasurePreserving.id β).prod hf).comp he

private theorem initial_add {l m : ℕ} {f : Space l → Space m}
    {ν : Measure (Space l)} {J K L : Measure (Space m)} [IsProbabilityMeasure K]
    (hp : IsProbabilityMeasure ν) (hf : MeasurePreserving f ν J)
    (hs : MeasurePreserving (fun z => z.1 + z.2) (J.prod K) L) :
    MeasurePreserving (fun z => f z.1 + z.2) (ν.prod K) L :=
  hs.comp (hf.prod (MeasurePreserving.id K))

end Keep

variable {n : ℕ} {P Q : Space n →ₗ[ℝ] Space n} (d : Planes.Decomposition P Q)
    (w : ℝ) (j : Bool) (x : Word n) (v : Reference) (k : Constants) (b : Heats)
    {c t r : ℝ}

local notation "S" => weak d w j
local notation "T" => parts d w (!j)
local notation "l" => Fintype.card S
local notation "m" => Fintype.card T
local notation "p" => Fintype.card (lowSet x d w j v)
local notation "q" => Fintype.card (parts d w j)
local notation "F" => design d w j x v
local notation "N" => warmRef x F r

def weakExtra := gaussian (basis l) (fun i => weakHeat d w j v k b i - 1)

instance weakExtra_probability : IsProbabilityMeasure (weakExtra d w j v k b) := by
  unfold weakExtra
  infer_instance

def partnerHeat (c r : ℝ) (i : Fin m) := (scale d w j 0 c i)^2*(v.g*v.r+r)

theorem warm_partner (hc : 0 ≤ c) (r : ℝ) :
    MeasurePreserving (warmNoise d w j c) (warmRef x F r)
      (gaussian (basis m) (partnerHeat d w j v c r)) :=
  (inserted_normal d w j hc (v.g*v.r+r)).comp (from_reference d w j x v r)

theorem partner_margin (hq : 0 ≤ v.g*v.r+r) (he : c^2*(v.g*v.r+r) ≤ t) (i : Fin m) :
    partnerHeat d w j v c r i ≤ t := by
  unfold partnerHeat scale
  split
  · exact he
  · simpa using (mul_nonneg (sq_nonneg c) hq).trans he

theorem remaining_heat (c t r : ℝ) (i : Fin m) :
    highHeat d w j v k 0 c t i - (scale d w j 0 c i)^2*r =
      t - partnerHeat d w j v c r i := by
  unfold highHeat partnerHeat scale
  split <;> ring

theorem partner_high (hc : 0 ≤ c) (hq : 0 ≤ v.g*v.r+r) (he : c^2*(v.g*v.r+r) ≤ t) :
    MeasurePreserving (fun z : Space q × Space m => warmNoise d w j c z.1 + z.2)
      ((N).prod (gaussian (basis m) (fun i =>
        highHeat d w j v k 0 c t i - (scale d w j 0 c i)^2*r))) (normal m t) := by
  let V := partnerHeat d w j v c r
  have hv (i : Fin m) : 0 ≤ V i := mul_nonneg (sq_nonneg _) hq
  have ht (i : Fin m) : 0 ≤ t - V i := sub_nonneg.mpr (partner_margin d w j v hq he i)
  have hh := FineBlock.gaussian_add (basis m) V (fun i => t-V i) hv ht
  simp only [add_sub_cancel, FineBlock.gaussian_const] at hh
  simp only [remaining_heat]
  exact initial_add (warmRef_prob x F r) (warm_partner d w j x v hc r) hh

theorem partner_noise (hc : 0 ≤ c) (hq : 0 ≤ v.g*v.r+r) (he : c^2*(v.g*v.r+r) ≤ t) :
    MeasurePreserving (fun z : Space q × (Space l × Space m) × Space p =>
      (z.2.1.1,warmNoise d w j c z.1 + z.2.1.2))
      ((N).prod (topup d w j x v k b c t r)) ((weakExtra d w j v k b).prod (normal m t)) := by
  let : IsProbabilityMeasure (α := Space q) (N) := warmRef_prob x F r
  exact keep_weak (weakExtra d w j v k b) (normal p (1-k.θ)) (partner_high d w j x v k hc hq he)

end Six.DirectSim
