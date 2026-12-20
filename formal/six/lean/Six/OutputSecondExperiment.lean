import Six.OutputSecondBlocks
import Six.OutputSecondSample
import Six.OutputSecondStep

/-! Conditional estimate at one receiver up to the remaining B and E
entropy. The inputs describe the interfering sender on its own sample
space. No independence between the predictor error and the original
noise is assumed. -/

noncomputable section
namespace Six.OutputSecond
open Letters.Channel GaussianInputs FrameLabel TerminalRows Comparison PilotCharge
  MeasureTheory InformationTheory PhasePrice Real ProbabilityTheory
open scoped ENNReal Classical

variable {n l r m : ℕ} {x y : Word n} {P Q : Space n →ₗ[ℝ] Space n}
    {d : Planes.Decomposition P Q} {w : ℝ} {j : Bool} {v : Reference} {k : Constants}
    (b : Blocks x y d w j v l r m)
    {Ω Ξ U : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ] [MeasurableSpace U]
    [StandardBorelSpace U] [Nonempty U]
    (μ : Measure Ω) (ν : Measure Ξ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {I : Ξ → x.I} {N : Ξ → Space l} {O : Ω → Space r × Space m} {δ a : ℝ}
    {C : Ω → U} {Z G R : Ω → Space m} {predict : U → Space m}

local notation "M" => Measure.prod μ ν
local notation "L" => (fun z : Ω × Ξ => b.pilot.lo (I (Prod.snd z)) + N (Prod.snd z))
local notation "X" => (b.pilot.act ∘ I ∘ Prod.snd)
local notation "Y" => (fun z : Ω × Ξ => result x a b.rest b.pilot.act (O (Prod.fst z),I (Prod.snd z)))
local notation "B" => (Prod.fst ∘ Y)
local notation "D" => (Prod.snd ∘ Y)
local notation "V" => (C ∘ Prod.fst)
local notation "S" => (fun z : Ω × Ξ => (L z,V z,B z))

def restEntropy (k : Constants) (a : ℝ) (I : Ξ → x.I) (N : Ξ → Space l)
    (O : Ω → Space r × Space m) (C : Ω → U) :=
  freshH (μ.prod ν) (fun z => b.pilot.lo (I z.2) + N z.2) (C ∘ Prod.fst)
    (b.pilot.act ∘ I ∘ Prod.snd) (fun z => b.rest (I z.2) + a • (O z.1).1) k.θ v.g

omit [StandardBorelSpace U] [Nonempty U] in
private theorem indep_retained (a : ℝ) (hc : Measurable C) (ho : Measurable O)
    (h : Draw x ν I N k.θ) (hg : Measurable G)
    (hi : IndepFun (fun ω => (C ω,(O ω).1)) G μ) :
    IndepFun (fun z : Ω × Ξ => (X z,L z,V z,b.rest (I z.2) + a • (O z.1).1))
      (G ∘ Prod.fst) M := by
  obtain ⟨hm,hn⟩ := Draw.facts x h
  have he := extend_indep μ ν (hc.prodMk ho.fst) hg hi
  let f := fun z : (U × Space r) × Ξ =>
    (b.pilot.act (I z.2),b.pilot.lo (I z.2)+N z.2,z.1.1,b.rest (I z.2)+a • z.1.2)
  have hI : Measurable (fun z : (U × Space r) × Ξ => I z.2) := hm.measurable.comp measurable_snd
  have hf : Measurable f := ((measurable_of_finite b.pilot.act).comp hI).prodMk
    ((((measurable_of_finite b.pilot.lo).comp hI).add (hn.comp measurable_snd)).prodMk
      (measurable_fst.fst.prodMk (((measurable_of_finite b.rest).comp hI).add
        (measurable_fst.snd.const_smul a))))
  exact he.comp hf measurable_id

private theorem risk_prod (R Z G : Ω → Space m) :
    risk M (R ∘ Prod.fst) (Z ∘ Prod.fst) (G ∘ Prod.fst) = risk μ R Z G := by
  simp only [risk,Function.comp_apply]
  rw [integral_fun_fst (fun z => ‖R z‖^2),integral_fun_fst (fun z => ‖Z z - G z‖^2),
    probReal_univ,one_smul,one_smul]

set_option maxHeartbeats 140000 in
theorem experiment_of_reading (hv : Valid v δ) (hs : 6*√v.g ≤ k.θ)
    (ha : a^2 = v.g) (ho : MeasurePreserving O μ b.clean) (hd : Draw x ν I N k.θ)
    (hc : Measurable C) (hp : Measurable predict) (hr : Measurable R)
    (hr' : MemLp R 2 μ) (hp' : MemLp (predict ∘ C) 2 μ)
    (hz : MeasurePreserving Z μ (stdGaussian (Space m)))
    (hg : MeasurePreserving G μ (stdGaussian (Space m)))
    (hj : IndepFun R G μ) (hi : IndepFun (fun ω => (C ω,(O ω).1)) G μ)
    (he : ∀ ω, (O ω).2 = R ω + Z ω + predict (C ω))
    (hf : mi μ O C ≠ ∞)
    (hread : Measurable B ∧ Measurable D ∧ MemLp B 2 M ∧ MemLp D 2 M ∧
    klDiv ((M).map Y) ((normal r v.g).prod (normal m v.g)) ≠ ∞ ∧ mi M L Y ≠ ∞ ∧
    remainder x y d w j k v a =
      pairH M B D v.g v.g - 2 * (mi M L Y).toReal -
      2 * (klDiv ((M).map L) (normal l (v.p+k.θ))).toReal) :
    remainder x y d w j k v a ≤
      directRef x d w (!j) v - FramePilotRef.loss x d w (!j) v k.θ +
      restEntropy b μ ν k a I N O C + 2 * (mi μ O C).toReal +
      OutputError.direct k v (risk μ R Z G) := by
  obtain ⟨hb,hD,_,hD',hJ,hI,hobs⟩ := hread
  have hk := indep_retained b μ ν a hc ho.measurable hd hg.measurable hi
  have hcost := cost_sample μ ν x a b.pilot.lo b.rest b.pilot.act ho.measurable hc hd
  have ht : v.g < k.θ := by
    linarith only [hs,(OutputError.powers hv.hg (OutputError.gain_le hv)).1,hv.hg]
  have h : Draw x M (I ∘ Prod.snd) (N ∘ Prod.snd) k.θ := by
    unfold Draw at hd ⊢
    exact hd.comp measurePreserving_snd
  have hx := (measurable_of_finite b.pilot.act).comp (Draw.facts x hd).1.measurable
  have h₁ : IndepFun X (fun z : Ω × Ξ => R z.1 + Z z.1) M :=
    (indepFun_prod (hr.add hz.measurable) hx).symm
  have h₂ : IndepFun (R ∘ Prod.fst) (G ∘ Prod.fst) M :=
    (extend_indep μ ν hr hg.measurable hj).comp measurable_fst measurable_id
  let shift := fun z : Space l × U × Space r => -(a • predict z.2.1)
  have hm : Measurable shift := ((hp.comp measurable_snd.fst).const_smul a).neg
  have hm' : MemLp (shift ∘ S) 2 M :=
    ((hp'.comp_measurePreserving measurePreserving_fst).const_smul a).neg
  have he' : (fun z => D z + shift (S z)) =
      receivedA X (R ∘ Prod.fst) (Z ∘ Prod.fst) a := by
    funext z
    change b.pilot.act (I z.2) + a • (O z.1).2 + -(a • predict (C z.1)) =
      b.pilot.act (I z.2) + a • (R z.1 + Z z.1)
    rw [he,smul_add,add_assoc,add_assoc,add_neg_cancel,add_zero]
  have hbound := direct_step x d w (!j) v b.pilot hv ha ht h (hr.comp measurable_fst)
    (hr'.comp_measurePreserving measurePreserving_fst) (hz.comp measurePreserving_fst)
    (hg.comp measurePreserving_fst) h₁ h₂ hk (hc.comp measurable_fst) hD hb hm hD' hm'
    he' hJ hI hf hcost
  rw [risk_prod] at hbound
  exact hobs.trans_le hbound

end Six.OutputSecond
