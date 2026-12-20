import Six.OutputSecondLaw
import Six.OutputSecondLow

/-! Replace the low coordinates by the independent pilot, while
retaining all the measured high coordinates. The two divergences
on the original clean and received words are calculated exactly. -/

noncomputable section
namespace Six.OutputSecond

open Letters.Channel GaussianInputs MeasureTheory ProbabilityTheory InformationTheory
  Real HeatShift
open scoped ENNReal

variable {n : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]
    (x y : Word n) (e : OrthonormalBasis κ ℝ (Space n)) (A : Finset κ)
    (a : ℝ) {g p q θ : ℝ}

def highH (g : ℝ) :=
  Heat.H (x.join y a).p (fun i => FrameLabel.project e Aᶜ ((x.join y a).X i)) g

private theorem to_real {K : ℝ≥0∞} {D E : ℝ} (hd : 0 ≤ D) (he : 0 ≤ E)
    (h : K ≤ ENNReal.ofReal (D/2) + ENNReal.ofReal (E/2)) :
    K ≠ ∞ ∧ 2*K.toReal ≤ D + E := by
  have hf : ENNReal.ofReal (D/2) + ENNReal.ofReal (E/2) ≠ ∞ := by finiteness
  have hh := ENNReal.toReal_mono hf h
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)] at hh
  exact ⟨ne_top_of_le_ne_top hf h, by linarith only [hh]⟩

theorem remove (Q : κ → ℝ)
    (ha : a^2 = g) (hg : 0 < g) (hq : 0 < q) (hp : 0 ≤ p) (hθ : g*q < θ)
    (hQ : ∀ i, 0 ≤ Q i) (hA : ∀ i ∈ A, Q i + 1 = q) :
    let T := TerminalScore.T1 e y.p y.X Q A
    pilotKL x y e A a p θ ≠ ∞ ∧
    (x.join y a).H g ≤ cross (x.join y a) e A g (p+g*q) +
      (highH x y e A a g - 2 * (pilotKL x y e A a p θ).toReal) +
        g*q*T/(θ-g*q) := by
  intro T
  have ht : 0 ≤ T := (TerminalScore.weighted e y.p y.X Q A (fun _ => 1)
    (fun _ => one_pos) (fun i => add_pos_of_nonneg_of_pos (hQ i) one_pos)).1
  have hc : CostLow.divergence (LowConditional.joint e y.p y.X A (fun _ => 1)) q =
      ENNReal.ofReal (T/2) :=
    LowConditional.divergence_eq e y.p y.X Q A (fun _ => 1)
      (fun _ => one_pos) (fun i => add_pos_of_nonneg_of_pos (hQ i) one_pos) hA
  have h := pilot_bound x y e A a ha hq hp hθ ht hc.le
  let R : κ → ℝ := fun _ => p+g*q-g
  have hb (i : κ) : R i + g = p+g*q := sub_add_cancel _ _
  have hr (i : κ) : 0 < R i + g := (hb i).symm ▸ (by positivity : 0 < p+g*q)
  have he : 0 ≤ g*q*T/(θ-g*q) := div_nonneg (by positivity) (sub_nonneg.mpr hθ.le)
  have hd := (TerminalScore.weighted e (x.join y a).p (x.join y a).X R A (fun _ => g)
    (fun _ => hg) hr).1
  rw [LowConditional.divergence_eq e _ _ R A (fun _ => g) (fun _ => hg) hr (fun i _ => hb i),
    show g*q*(T/2)/(θ-g*q) = g*q*T/(θ-g*q)/2 by ring] at h
  obtain ⟨hf,hu⟩ := to_real hd he h
  have hc' := conditional_heat (x.join y a) e A R hg (fun i _ => hb i)
  change 2 * (pilotKL x y e A a p θ).toReal ≤
    TerminalSegment.conditional e (x.join y a).p (x.join y a).X R (fun _ => g) A +
      g*q*T/(θ-g*q) at hu
  rw [hc'] at hu
  refine ⟨hf, ?_⟩
  unfold highH
  linarith only [hu]

end Six.OutputSecond
