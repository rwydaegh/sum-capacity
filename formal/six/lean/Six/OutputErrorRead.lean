import Six.OutputErrorWire

/-! # Measurability of the two physical endpoint experiments -/

noncomputable section
namespace Six.OutputError.Reading

open Letters Letters.Channel MeasureTheory ProbabilityTheory Smoothed Real
  PilotCharge Comparison Frames FrameLabel OutputSecond OutputSecond.Canonical
  Six.OutputError.Gaussian FineRotation
open scoped ENNReal ProbabilityTheory RealInnerProductSpace Classical

variable {n : ℕ} (x y : Word n) {P Q : Space n →ₗ[ℝ] Space n}
    (d₀ : Planes.Decomposition P Q) (w : ℝ) (r : Bool) (v : Reference) (k : Constants)
    (s : Labels y k (design d₀ w r y v))
    (t : Labels x k (design d₀ w (!r) x v)) (a ξ : ℝ)

local notation "F" => design d₀ w (!r) x v
local notation "G" => design d₀ w r y v
local notation "S" => activeSet y d₀ w r v
local notation "b" => MeanDegrade.count d₀ w r
local notation "B" => Space b
local notation "m" => dimA x d₀ w (!r) v
local notation "A" => Space (Fintype.card (parts d₀ w r))
local notation "E" => Space (Fintype.card (AngleTerminal.indices d₀ w))
local notation "U" => Space (Fintype.card ((S)ᶜ : Finset (Fin (PilotCharge.Design.dimK G))))
local notation "e" => restBasis d₀ w r
local notation "R" => primeArrange y d₀ w r v
local notation "Ω" => Base y G S
local notation "Ξ" => Direct x F
local notation "Φ" => Ξ × State y G S b
local notation "Δ" => ((Ω × Ξ) × B) × B
local notation "β" => A × U × A
local notation "λ₀" => (Tag x F × U × A) × E
local notation "O" => OutputSecond.Canonical.observed x y d₀ w r v k
local notation "C" => data y k G s S R (d v.g) ξ
local notation "H" => restSplit d₀ w r
local notation "A₀" => cleanSplit x d₀ w r v
local notation "D" => d v.g
local notation "τ" => (1-k.θ)
local notation "Y" => (R ∘ Pilot.cleanHigh y k G S ∘ (@Prod.fst (Pilot.CleanState y G S) A) ∘ (@Prod.fst Ω Ξ))

local notation "T" => record y d₀ w r v k s ξ
local notation "W" => withLetter T (@id (β × Ξ))
local notation "L" => kept x y d₀ w r v a
local notation "N" => reconstruct x y d₀ w r v ξ
local notation "Z" => reported x y d₀ w r v k s a ξ


variable {i j : Row}
    (h : PilotCharge.Record y k (design d₀ w r y v) s v j i)
    (h' : PilotCharge.Record x k (design d₀ w (!r) x v) t v i j)

include h in
theorem record_meas : Measurable T :=
  (((Pilot.mean_meas y k G s h S (1+ξ/4)).comp measurable_fst).add measurable_snd).prodMk
    ((Pilot.clean_side_meas y k G S).comp measurable_fst)

include h in
theorem reported_meas : Measurable Z := by
  have hc := OutputSecond.Canonical.data_meas y k G s h S R D ξ
  have ho := observed_meas x y d₀ w r v k
  have hd : Measurable (fun z : Φ => (show Space (Fintype.card (parts d₀ w (!r))) from
      (F).symbol z.1.2) + a • (O z.2).1) :=
    ((measurable_of_finite (F).symbol).comp measurable_fst.snd).add
      ((ho.fst.comp measurable_snd).const_smul a)
  exact ((measurable_fst.fst.fst.prodMk (hc.comp measurable_snd)).prodMk
    measurable_fst.fst.snd).prodMk ((H).measurable.comp hd).snd

include h' in
theorem perturbed_meas : Measurable (perturbed x y d₀ w r v k t a) := by
  have hr := direct_meas x d₀ w r v k t h' a
  rw [funext (perturbed_eq x y d₀ w r v k t a)]
  exact (incoming_meas x y d₀ w r v k).add (hr.comp measurable_fst)

end Six.OutputError.Reading
