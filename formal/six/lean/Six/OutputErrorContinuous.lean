import Six.OutputErrorRisk
import Six.OutputErrorInterval

/-! # Prediction with continuously many classes given the clean pilot

Apply the finite-label prediction theorem after matching the two
entropy averages, the divergence average and all quadratic moments.
No optimizer has to be chosen measurably across the pilot readings.
-/

noncomputable section
namespace Six.OutputError

open Letters Letters.Entropy Letters.Channel MeasureTheory Label
  FineInformation PilotCharge Real Finset
open Letters.FiniteLabels (laws)

variable {n : ℕ} (x : Word n) (F : Design x)

local notation "Idx" => Fin F.count

abbrev centeredWord (p : Law Idx) : Word F.dimV where
  I := Fin F.count
  p := p
  X := ShiftLaw.center p F.symbol
  centered := by
    simp only [ShiftLaw.center,smul_sub,sum_sub_distrib,← sum_smul,p.total,one_smul,sub_self]

variable (p : Law (Fin F.count)) {α : Type} [Fintype α] (s : Label.Split p α)
local notation "W" => centeredWord x F p

theorem centered_output (u : ℝ) :
    s.outputInfo (ShiftLaw.units (√u) (W).X) =
      s.outputInfo (ShiftLaw.units (√u) F.symbol) := by
  let m := (√u)⁻¹ • (∑ i, p.prob i • F.symbol i)
  have he : ShiftLaw.units (√u) (W).X =
      fun i => ShiftLaw.units (√u) F.symbol i - m := by
    funext i
    exact smul_sub _ _ _
  rw [he]
  simp only [Split.outputInfo,gaussian_eq,entropy_sub]

theorem centered_dev (u : ℝ) :
    FineBlock.condD F.basis W s F.Q u = s.avg (classD x F u) := by
  apply sum_congr rfl
  intro a _
  refine congrArg (s.weight.prob a * ·) ?_
  let m := ∑ i, (s.post a).prob i • F.symbol i
  have he : ((W).fiber s a).X = fun i => F.symbol i - m := by
    funext i
    simp only [centeredWord,Word.fiber,Word.μ,ShiftLaw.center,smul_sub,sum_sub_distrib,
      ← sum_smul,(s.post a).total,one_smul,m]
    abel
  have hs : FineDiagonal.centers F.basis ((W).fiber s a).X (fun _ => u) =
      fun i => FineDiagonal.centers F.basis F.symbol (fun _ => u) i -
        FineRotation.diag F.basis (fun _ => (√u)⁻¹) m := by
    funext i
    unfold FineDiagonal.centers
    rw [he]
    exact map_sub _ _ _
  unfold HeatBlocks.D HeatBlocks.H
  rw [hs]
  erw [entropy_sub (s.post a) (FineDiagonal.centers F.basis F.symbol (fun _ => u))
    (FineRotation.diag F.basis (fun _ => (√u)⁻¹) m)]
  simp only [HeatBlocks.energy,he,classD,gaussian_eq]
  rfl

variable {Ω : Type} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
    (P : Ω → Law (Fin F.count))

def observedInfo (t : ℝ) := 2 * (gaussian (ShiftLaw.units (√t) F.symbol) p.prob -
    ∫ w, gaussian (ShiftLaw.units (√t) F.symbol) (P w).prob ∂ν)

set_option maxHeartbeats 450000 in
theorem continuous_prediction {ξ R : ℝ} (hξ : 0 < ξ) (hξ' : ξ < 1)
    (hQ : ∀ l, 0 ≤ F.Q l) (hQ' : ∀ l, F.Q l ≤ 1)
    (hP : Measurable (fun ω => (P ω).prob))
    (hm : ∀ i, ∫ w, (P w).prob i ∂ν = p.prob i)
    (hR : ∀ f, R ≤ ∫ w, trialRisk (W).X f (P w).prob ∂ν) :
    R ≤ predictK ξ * (observedInfo x F p ν P 1 - observedInfo x F p ν P (1+ξ) +
      ∫ w, classD x F 1 (P w).prob ∂ν) := by
  let G (t : ℝ) := gaussian (ShiftLaw.units (√t) F.symbol)
  let A : ((Idx × Idx) ⊕ Option Bool) → (Idx → ℝ) → ℝ
    | .inl (i,j) => fun q => q i*q j
    | .inr none => classD x F 1
    | .inr (some false) => G 1
    | .inr (some true) => G (1+ξ)
  have hc : ∀ l, ContinuousOn (A l) (laws Idx) := by
    rintro (⟨i,j⟩|z)
    · exact ((continuous_apply i).mul (continuous_apply j)).continuousOn
    cases z with
    | none => exact classD_cont x F 1
    | some z => cases z <;> exact FiniteLabels.continuousOn_entropy _
  obtain ⟨β,hβ,t,ht⟩ := finite_match ν P hP hm A hc
  have hlow : R ≤ mmse W t 1 := by
    apply le_ciInf
    intro f
    have hu := risk_match (W).X f ν P t hP (fun i j => ht (.inl (i,j)))
    have hh := (hR f).trans_eq hu.symm
    have hu' : ShiftLaw.units (√(1:ℝ)) (W).X = (W).X := by
      funext i
      simp only [ShiftLaw.units,sqrt_one,inv_one,one_smul]
    rw [FineInformation.risk, hu']
    exact hh
  have he := hlow.trans (prediction (FineBlock.profile F.basis W t F.Q hQ hQ') hξ hξ')
  rw [centered_output x F p t 1,centered_output x F p t (1+ξ),centered_dev x F p t 1] at he
  change _ ≤ predictK ξ * (2*(G 1 p.prob - t.avg (G 1)) -
    2*(G (1+ξ) p.prob - t.avg (G (1+ξ))) + t.avg (classD x F 1)) at he
  have h₁ : t.avg (G 1) = _ := ht (.inr (some false))
  have h₂ : t.avg (G (1+ξ)) = _ := ht (.inr (some true))
  have h₃ : t.avg (classD x F 1) = _ := ht (.inr none)
  rw [h₁,h₂,h₃] at he
  exact he

end Six.OutputError
