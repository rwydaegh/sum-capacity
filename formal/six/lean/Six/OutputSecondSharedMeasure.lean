import Six.OutputSecondClasses
import Six.OutputSecondSharedDraw
import Six.OutputSecondPostShared
import Six.OutputSecondMixture

/-! The two independent sender experiments give precisely the entropy
used for the shared-coordinate loss, after centering in each class. -/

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
    (E : Finset (Fin F.dimV)) (R : Finset (Fin G.dimV))
    (h : Fin m ≃ ↥E) (h' : Fin m ≃ ↥R) (a : ℝ)
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {L : Ω → Tag y G} {I : Ω → Fin G.count} {Z : Ω → Space G.dimV}
    {X : Direct x F × Ω → Space m} {g : ℝ}

local notation "ρ" => tableLaw x k F s hs hp
local notation "ν" => tableLaw y k G t ht hq
local notation "P" => Measure.prod ρ μ
local notation "Φ" => Direct x F
local notation "S" => (fun z : Φ × Ω => (Prod.fst (Prod.fst z),L (Prod.snd z)))
local notation "J" => (fun z : Φ × Ω => (Prod.snd (Prod.fst z),I (Prod.snd z)))
local notation "D" => ResidualProject.read G.basis R h'
local notation "V" => (fun i => ResidualProject.read F.basis E h (F.symbol i))
local notation "W" => (fun i => (D) (G.symbol i))
local notation "N" => (fun z : Φ × Ω => a • (D) (Z (Prod.snd z)))
local notation "T" => (gather x y F G ∘ S)
local notation "K" => letterClasses x y k F G s t hs ht hp hq
local notation "p" => post x y k F G s t
local notation "B" => superpose V W a

set_option maxHeartbeats 450000 in
theorem shared_measure
    (hj : MeasurePreserving (fun z => ((L z,I z),Z z)) μ
      ((ν).prod (stdGaussian (Space G.dimV))))
    (hd : MeasurePreserving D (stdGaussian (Space G.dimV)) (stdGaussian (Space m)))
    (ha : a^2 = g) (hg : 0 < g)
    (he : ∀ z, X z = V z.1.2 + a • (D) (G.symbol (I z.2) + Z z.2))
    (hk : givenD P S X (normal m g) ≠ ∞) :
    sideH P S X g =
      ∫ z, sharedReading x y k F G s t E R h h' a g z ∂(law x k F).prod (law y k G) := by
  obtain ⟨hu,hw⟩ := shared_draw x y k F G s t hs ht hp hq μ hj hd ha
  have hL : Measurable T := hw.measurable.fst.fst
  have hJ : Measurable J := hw.measurable.fst.snd
  have hN : Measurable N := hw.measurable.snd
  have hX (z) : X z = (B) (J z) + N z := by
    rw [he,map_add,smul_add,← add_assoc]
    rfl
  have hx : Measurable X := by
    rw [funext hX]
    exact ((measurable_of_finite B).comp hJ).add hN
  have hz : MeasurePreserving (Z ∘ Prod.snd) P (stdGaussian (Space G.dimV)) :=
    measurePreserving_snd.comp (hj.comp measurePreserving_snd)
  have hn : MemLp N 2 P :=
    (show MemLp ((D) ∘ Z ∘ Prod.snd) 2 P from
      IsGaussian.memLp_two_id.comp_measurePreserving (hd.comp hz)).const_smul a
  have hx' : MemLp X 2 P := by
    rw [funext hX]
    exact (finite_signal P B hJ).add hn
  have hp' := post_measurable x y k F G s t hp hq
  have hm := displacement_meas B p hp'
  have hm' := displacement_mem B p P hp' hL
  refine shared_posterior x y k F G s t hs ht E R h h' a P hg hx hm.neg hx' hm'.neg hk hu ?_
  have hc := noisy_classes B P (K).posterior hL hx hm hw.map_eq hJ hN hX
  filter_upwards [hc] with u hu'
  exact hu'.trans (centered_sum V W a ((s u.1.1).post u.2.1) ((t u.1.2).post u.2.2) g)

end Six.OutputSecond
