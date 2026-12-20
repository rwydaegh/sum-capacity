import Six.EntranceRealInformation
import Six.EntranceRealClassCost
import Six.EntranceRealWeak

/-! The two information charges used on the entrance path. Each
hypothesis about a channel is expressed as a joint law. The first
charge uses the energies of the two additional pilot readings. The
second uses the heat of the independent interfering word alone. -/

noncomputable section
namespace Six.EntranceReal.Classes

open Letters Letters.Channel Letters.Entropy MeasureTheory ProbabilityTheory HeatBlocks
  Comparison Comparison.TwoRows HighExtras
open scoped ENNReal ProbabilityTheory

variable {ι κ Ω Ω' : Type} [Fintype ι] [Fintype κ]
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {n : ℕ} (a : Classes ι κ (Space n) Ω)
    {ν : Measure Ω'} [IsProbabilityMeasure ν] {R : Ω' → Ω} (hR : MeasurePreserving R ν a.μ)
    (p : Ω' → Law ι) (hp : Measurable (fun z => (p z).prob))
    (Q T : κ → ℝ)

def charge := cost a.e Q a.μ a.p a.X T

theorem charge_nonneg (hQ : ∀ i, 0 ≤ Q i) (ht : ∀ i, 0 < T i) :
    0 ≤ a.charge Q T := cost_nonneg _ _ _ _ _ _ hQ ht

theorem coarse_refine (ha : a.p = a.q) :
    cost a.e Q ν (a.q ∘ R) (a.refine p hR hp).X T = a.charge Q T := by
  let := a.prob
  have hi := regular_refined a.e Q a.μ a.q a.q a.x a.hq a.hq T
  unfold charge
  rw [ha]
  exact hR.hasLaw.integral_comp hi.aestronglyMeasurable

variable [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {W A : Type} [MeasurableSpace W] [MeasurableSpace A]
    (μ : Measure W) [IsProbabilityMeasure μ]
    {S : W → A} {V : W → Space n} {l m : ℕ} {X : W → Space l} {Y : W → Space m}
    {k : Constants} {f : Frame} {j : Row}

local notation "c" => a.refine p hR hp

theorem disclosed (hQ : ∀ i, 0 ≤ Q i) (ht : ∀ i, 0 < T i)
    (hs : Measurable S) (hv : Measurable V) (hx : Measurable X) (hy : Measurable Y)
    (hθ : 0 < k.θ) (hi : Integrable (fun ω => ‖X ω‖^2) μ)
    (hj : Integrable (fun ω => ‖Y ω‖^2) μ)
    (h₁ : (∫ ω, ‖X ω‖^2 ∂μ) ≤ j.eB)
    (h₂ : (∫ ω, ‖Y ω‖^2 ∂μ) ≤ 2*k.θ*f.B + 2*j.eB)
    (ho : a.Represents T μ S V)
    (hn : (c).Represents T (pair μ l m k.θ) (tag S X Y) (fun z => V z.1.1)) :
    (c).charge Q T ≤ a.charge Q T + disclosure k f j := by
  have he (i : κ) := add_pos_of_nonneg_of_pos (hQ i) (ht i)
  have hd := a.charge_nonneg Q T hQ ht
  have hu := Represents.loss_eq a T μ S V Q ht he hs hv ho
  have hm : Measurable (tag S X Y) := by unfold tag; fun_prop
  have hv' := Represents.loss_eq (c) T _ _ _ Q ht he hm (hv.comp measurable_fst.fst) hn
  refine (ENNReal.ofReal_le_ofReal_iff (add_nonneg hd (disclosure_nonneg k f j))).mp ?_
  unfold charge
  rw [← hv',disclosure,← add_assoc]
  exact HighExtras.twice μ _ hs hv hx hy hθ hi hj h₁ h₂ hu.le hd

variable {ι' κ' Ω₁ : Type} [Fintype ι'] [Fintype κ']
    [MeasurableSpace Ω₁] [MeasurableSpace ι'] [MeasurableSingletonClass ι']
    {n' : ℕ} (d : Classes ι' κ' (Space n') Ω₁) (B : κ' → ℝ)
    {t : ℝ} {J U C : Type} [MeasurableSpace J] [MeasurableSpace U] [MeasurableSpace C]
    [StandardBorelSpace C] [Nonempty C] (ρ : Measure J) [IsProbabilityMeasure ρ]
    {L : W → A} {Z : W → C} {O : W → Space n'} {K : J → U} {F : Space n' × J → Space n}

theorem later (hQ : ∀ i, 0 ≤ Q i) (ht : ∀ i, 0 < T i)
    (hB : ∀ i, 0 ≤ B i) (hh : 0 < t)
    (hL : Measurable L) (hZ : Measurable Z) (hO : Measurable O)
    (hK : Measurable K) (hF : Measurable F)
    (hw : d.Represents (fun _ => t) μ (fun w => (L w,Z w)) O)
    (ho : a.Represents T (μ.prod ρ) (fun z => (L z.1,K z.2)) (fun z => F (O z.1,z.2)))
    (hn : (c).Represents T (μ.prod ρ) (fun z => ((L z.1,K z.2),Z z.1))
      (fun z => F (O z.1,z.2))) :
    (c).charge Q T ≤ a.charge Q T + d.heated B t := by
  have he (i : κ) := add_pos_of_nonneg_of_pos (hQ i) (ht i)
  have hd := a.charge_nonneg Q T hQ ht
  have hw' : 0 ≤ d.heated B t := d.charge_nonneg B _ hB (fun _ => hh)
  have hs : Measurable (fun z : W × J => (L z.1,K z.2)) :=
    (hL.comp measurable_fst).prodMk (hK.comp measurable_snd)
  have hy : Measurable (fun z : W × J => F (O z.1,z.2)) :=
    hF.comp ((hO.comp measurable_fst).prodMk measurable_snd)
  have hx := Represents.loss_eq d _ μ _ _ B (fun _ => hh)
    (fun i => add_pos_of_nonneg_of_pos (hB i) hh) (hL.prodMk hZ) hO hw
  have hu := Represents.loss_eq a T _ _ _ Q ht he hs hy ho
  have hv := Represents.loss_eq (c) T _ _ _ Q ht he (hs.prodMk (hZ.comp measurable_fst)) hy hn
  refine (ENNReal.ofReal_le_ofReal_iff (add_nonneg hd hw')).mp ?_
  rw [ENNReal.ofReal_add hd hw']
  unfold heated charge
  rw [← hv,← hu,← hx,← mul_add]
  exact mul_le_mul_right (weak_information μ ρ _ _ hL hZ hO hK hF) 2

end Six.EntranceReal.Classes
