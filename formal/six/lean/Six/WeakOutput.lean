import Six.WeakNoise
import Six.LowConditional
import Six.FrameOutput

/-! # The initial Gaussian partner from the output divergence

Use the full diagonal divergence of the received word. The selected
coordinates have common reference variance H. Keep all other coordinates
when sampling their Gaussian partner, then add noise to both readings.
-/

noncomputable section
namespace Six.WeakNoise

open Letters.Channel GaussianInputs MeasureTheory ProbabilityTheory InformationTheory
  LowTransport LowDisintegrate
open scoped ENNReal

variable {l : ℕ} {A B C : Type} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
  (μ : Measure (A × Space l)) [IsProbabilityMeasure μ]
  (ρ : Measure A) [IsProbabilityMeasure ρ]
  (ν : Measure B) [IsProbabilityMeasure ν] (F : A × B → C)
  {q r D : ℝ}

theorem from_kl (hF : Measurable F) (hq : 0 < q) (hr : 0 ≤ r) (hd : 0 ≤ D)
    (h : klDiv μ (ρ.prod (normal l q)) ≤ ENNReal.ofReal (D/2)) :
    ∃ γ, IsProbabilityMeasure γ ∧
      LowTransport.Plan (read (μ.map Prod.swap) ν F r) (normal l (q+r)) γ ∧
      Integrable (fun z => ‖z.1.1-z.2‖^2) γ ∧ cost γ ≤ q*D := by
  rw [LowDisintegrate.chain] at h
  have hc : 2 * conditionalKL μ (normal l q) ≤ ENNReal.ofReal D := by
    have hh := (le_add_self (a := conditionalKL μ (normal l q)) (b := klDiv μ.fst ρ)).trans h
    rw [ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ) < 2), ENNReal.ofReal_ofNat,
      ENNReal.le_div_iff_mul_le (by simp) (by simp), mul_comm] at hh
    exact hh
  obtain ⟨π,hπ,hp,hi,he⟩ := LowPartner.plan (P := μ) measurable_fst measurable_snd hq hd
    (by change 2 * conditionalKL (μ.map id) (normal l q) ≤ _; simpa only [Measure.map_id] using hc)
  let : IsProbabilityMeasure (μ.map Prod.swap) :=
    (Measure.isProbabilityMeasure_map_iff measurable_swap.aemeasurable).mpr inferInstance
  obtain ⟨γ,hγ,hy,hint,hcost⟩ := extend (μ.map Prod.swap) ν F hF hq.le hr hp hi
  exact ⟨γ,hγ,hy,hint,hcost.trans_le he⟩

variable {n : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]
    (x y : Word n) (e : OrthonormalBasis κ ℝ (Space n))
    (S : Finset κ) (g a : ℝ) (R : κ → ℝ)

def output :=
  (LowConditional.joint e (x.join y a).p (x.join y a).X S (fun _ => g)).map Prod.swap

theorem initial (G : Space (Fintype.card ↥(Sᶜ : Finset κ)) × B → C)
    (hG : Measurable G) (hg : 0 < g) (hq : 0 < q) (hr : 0 ≤ r)
    (hR : ∀ i, 0 < R i) (hs : ∀ i ∈ S, R i = q) :
    ∃ γ, IsProbabilityMeasure γ ∧
      LowTransport.Plan (read (output x y e S g a) ν G r)
        (normal (Fintype.card S) (q+r)) γ ∧
      Integrable (fun z => ‖z.1.1-z.2‖^2) γ ∧
      cost γ ≤ q * FrameOutput.divergence x y e g a R := by
  have hh := LowConditional.joint_kl e (x.join y a).p (x.join y a).X
    (fun i => R i - g) S (fun _ => g) (fun _ => hg) (by simpa only [sub_add_cancel])
  simp only [sub_add_cancel] at hh
  rw [LowAxes.block_normal S R hs] at hh
  exact from_kl _ _ ν G hG hq hr (FrameOutput.divergence_nonneg x y e hg a R hR) hh.le

end Six.WeakNoise
