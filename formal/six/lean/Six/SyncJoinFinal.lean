import Six.SyncJoinAssembly
import Six.SyncJoinInitial
import Six.SyncJoinRelax
import Six.MeanDegradeInput

/-! Synchronization starting with the true joint reading and ending
with the terminal information of the retained pilot and label. -/

noncomputable section
namespace Six.SyncJoin
open MeasureTheory ProbabilityTheory InformationTheory Letters Letters.Channel
  Real SyncComplement Comparison PilotCharge Filter
open scoped ENNReal

variable {b : Base} {r : Margin b} {n l j : ℕ} (x : Word n) (k : Constants)
    (d : Design x) (t : Labels x k d) {v : Reference} {i z : Row}
    (h : Record x k d t v i z) (c : Fin d.dimV → ℝ)
    (s : Setup d.dimK d.dimV) (q : Heats) (a : Accuracy r k.ε)
    (A : Space (d.dimK+d.dimV) →L[ℝ] Space l)
    (B : Space (d.dimK+d.dimV) →L[ℝ] Space j)
    {Ξ : Type} [MeasurableSpace Ξ] {ν : Measure Ξ} [IsProbabilityMeasure ν]
    (Z : Ξ → Space (d.dimK+d.dimV)) (N : Ξ → Space d.dimK)
    (g : Fin d.dimK → ℝ) {κ u : ℝ}

local notation "μX" => source x k d t h
local notation "X" => MeanDegrade.input x k d t c
local notation "W" => sndMap d.dimK d.dimV

/-- All input statistics in this comparison use the same second law.
The assumptions on the positive Gaussian noise allow dependence on the
displacement. The residual estimates are required only on finite words. -/
theorem comparison
    (hs : ∀ l, AxisBound r (s.L l)) (hθ : 0 < k.θ) (hT : 0 < s.T)
    (hend : 1+q.ξend ≤ s.kStar r.lam) (Q : Fin d.dimK → ℝ)
    (hq : ∀ l, 0 ≤ Q l) (hQ : s.P = fun l => Q l+k.θ)
    (hz : Measurable Z) (hn : Measurable N) (hj : MemLp Z 2 ν)
    (hz₀ : ∫ ω, Z ω ∂ν = 0)
    (hu : 0 < u) (hκ : 0 ≤ κ) (hg : ∀ l, 0 < g l) (hub : ∀ l, g l ≤ κ)
    (ht : s.t = fun l => g l+2*u) (hc : κ/u^2 ≤ r.c₀/8)
    (hw : ν.map (fun ω => (W (Z ω),N ω)) = (ν.map (W ∘ Z)).prod (HeatBlocks.gaussian (axes d.dimK) g))
    (hf : s.beforeKL μX ν X Z N g ≠ ∞)
    (hp : 0 < v.p+k.θ)
    (he : s.ResidualEstimates (μ := μX) (ν := ν) a A B X Z hs (v.p+k.θ) q.H) :
    Nonempty (Approximation a (s.before μX ν X Z N g)
      (MeanDegrade.terminalInfo x k d t h s.T q c - FramePilotRef.atHeat x d Q (k.θ+s.T))
      (v.p+k.θ) (hot μX (A ∘ X) (B ∘ X) (v.p+k.θ) q.H) (s.power ν Z) (s.cov ν Z)
      (marginal ν (W ∘ Z) 1 1.6)) := by
  have hx := MeanDegrade.input_meas x k d t h c
  have hi := MeanDegrade.input_lp x k d t h c
  have hx₀ := MeanDegrade.input_center x k d t h c hθ
  have hI := s.before_le hx hz hn hi hj hu hκ hg hub ht hw hf
  obtain ⟨p⟩ := s.approximate a A B X Z hs hx hz hi hj hx₀ hz₀ hp q.H_pos hc he hI
  exact relax p (finish_le x k d t h c s q hθ hT hend Q hq hQ)

end Six.SyncJoin
