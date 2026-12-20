import Six.EntranceRealPilots
import Six.EntranceRealPair
import Six.EntranceRealStart

/-! Forgetting the extra pilot is measure preserving on the two original
labels. All costs computed before that disclosure are unchanged,
including the joint divergence and the private residual power. -/

noncomputable section
namespace Six.EntranceReal.Classes

open MeasureTheory Letters Letters.Entropy Letters.ShiftLaw Comparison HeatBlocks Real
open scoped Classical

variable {ι κ E Ω Ω' : Type} [Fintype ι] [Fintype κ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace Ω] [MeasurableSpace Ω'] (a : Classes ι κ E Ω)
    {ν : Measure Ω'} [IsProbabilityMeasure ν] {L : Ω' → Ω} (hL : MeasurePreserving L ν a.μ)
    (p : Ω' → Law ι) (hp : Measurable (fun z => (p z).prob))

def refine (hL : MeasurePreserving L ν a.μ)
    (hp : Measurable (fun z => (p z).prob)) : Classes ι κ E Ω' where
  e := a.e
  row := a.row
  μ := ν
  prob := inferInstance
  x := a.x
  q := a.q ∘ L
  p := p
  hq := a.hq.comp hL.measurable
  hp := hp

theorem private_refine : (a.refine p hL hp).privateCost = a.privateCost :=
  hL.hasLaw.integral_comp a.private_integrable.aestronglyMeasurable

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem shared_refine (v : Reference) : (a.refine p hL hp).sharedCost v = a.sharedCost v := by
  let := a.prob
  have hi := regular_refined a.e (a.Q v) a.μ a.q a.q (mask a.e a.x a.shared)
    a.hq a.hq (fun _ => v.g)
  exact hL.hasLaw.integral_comp hi.aestronglyMeasurable

omit [BorelSpace E] in
theorem correlation_refine {t ρ : ℝ}
    (hc : ∀ᵐ w ∂a.μ, Heat.Correlation (a.q w) (units (√t) (a.X w)) ρ) :
    ∀ᵐ w ∂(a.refine p hL hp).μ, Heat.Correlation ((a.refine p hL hp).q w)
      (units (√t) ((a.refine p hL hp).X w)) ρ :=
  hL.quasiMeasurePreserving.ae hc

end Six.EntranceReal.Classes

/-! The shared cost and private power in the path are exactly the
two quantities already measured from the selected posterior tables. -/

noncomputable section
namespace Six.EntranceReal.Pilots

open Letters Letters.Channel Letters.Entropy Letters.ShiftLaw
  MeasureTheory ProbabilityTheory Comparison PilotCharge Finset
open scoped ENNReal ProbabilityTheory RealInnerProductSpace

variable {n : ℕ} (x y : Word n) (k : Constants)
    (F : Design x) (G : Design y)
    (s : Labels x k F) (t : Labels y k G)
    (hs : Measurable (fun z => (s z).weight.prob))
    (ht : Measurable (fun z => (t z).weight.prob))
    (hp : Measurable (fun z i => ((s z).post i).prob))
    (hq : Measurable (fun z i => ((t z).post i).prob))
    (S : Finset (Fin F.dimV)) (V : Fin G.count → Space F.dimV) (a : ℝ)

local notation "B" => coarse x y k F G s t hs ht S (Pair.signal F.symbol V a) hp hq
local notation "Ω₀" => joint x y k F G s t hs ht
local notation "P" => post x y k F G s t

theorem shared_eq : (B).shared = S := by
  ext i
  simp [Classes.shared,coarse]

theorem private_cost (hv : ∀ l ∈ Sᶜ, ∀ j, ⟪F.basis l,V j⟫ = 0) :
    (B).privateCost = ∫ z, partEnergy x k F s Sᶜ z ∂law x k F := by
  have he (z : Point x y F G) (i : LabelIndex x F) (j : LabelIndex y G) :
      (B).privateEnergy (z,(i,j)) =
      ∑ l ∈ Sᶜ, HeatBlocks.energy F.basis ((s z.1).post i) (center ((s z.1).post i) F.symbol) l := by
    have hh : (fun a b : Fin F.dimV => Classical.propDecidable (a = b)) =
        instDecidableEqFin F.dimV := Subsingleton.elim _ _
    rw [Classes.privateEnergy, shared_eq,hh]
    exact Pair.private_sum F.basis S ((s z.1).post i) ((t z.2).post j) F.symbol V a hv
  unfold Classes.privateCost
  erw [average x y k F G s t hs ht _ (B).private_integrable]
  simp only [he,← sum_mul,← mul_sum,Law.total,mul_one]
  erw [integral_fun_fst (partEnergy x k F s Sᶜ), probReal_univ,one_smul]

variable (v : Reference) {m : ℕ} (h : Fin m ≃ ↥S)

set_option maxHeartbeats 550000 in
theorem shared_cost (hg : 0 < v.g) :
    (B).sharedCost v =
      PilotCharge.star x y k F G s t (fun i => ResidualProject.read F.basis S h (F.symbol i))
        (fun j => ResidualProject.read F.basis S h (V j)) a v.g (v.g*v.r + v.g*(1+v.g*v.r)) := by
  have hQ (l : Fin F.dimV) : (B).Q v l = if l ∈ S then v.g*v.r*(1+v.g) else 0 := by
    simp [Classes.Q,coarse,offset]
  let g (w : Side x y F G) := HeatBlocks.D F.basis (P w)
    (center (P w) (mask F.basis (Pair.signal F.symbol V a) S)) ((B).Q v) (fun _ => v.g)
  have hi : Integrable g Ω₀ :=
    regular_refined F.basis ((B).Q v) Ω₀ P P (mask F.basis (Pair.signal F.symbol V a) S) (post_measurable x y k F G s t hp hq)
      (post_measurable x y k F G s t hp hq) (fun _ => v.g)
  have hh : (fun a b : Fin F.dimV => Classical.propDecidable (a = b)) =
      instDecidableEqFin F.dimV := Subsingleton.elim _ _
  rw [Classes.sharedCost,shared_eq,hh]
  change (∫ w, g w ∂Ω₀) = _
  rw [average x y k F G s t hs ht g hi]
  unfold PilotCharge.star starReading
  apply integral_congr_ae
  refine ae_of_all _ fun z => sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  exact congrArg (((s z.1).weight.prob i * (t z.2).weight.prob j) * ·)
    (Pair.shared F.basis S h ((s z.1).post i) ((t z.2).post j) F.symbol V a _ _ _ hQ hg)

end Six.EntranceReal.Pilots
