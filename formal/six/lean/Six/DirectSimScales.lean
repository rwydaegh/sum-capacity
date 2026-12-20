import Six.DirectSimLaw
import Six.CrossWeakScales

/-! The two receiver scales give a simulation whenever the fixed
noise budget dominates 3g(D+5). This holds for all small gains. -/

noncomputable section
namespace Six.DirectSim

open MeasureTheory ProbabilityTheory Letters.Channel Comparison CrossWeak TerminalRows
  LowShift Filter
open scoped Topology

variable (v : Reference) (k : Constants) (b : Heats) {δ : ℝ}

theorem factor_dA (hv : Valid v δ) : factor v k b false = dA k v b := by
  apply (sq_eq_sq₀ (factor_bounds v k b hv false).1.le (dA_pos k v b hv).le).mp
  rw [factor_private v k b hv,dA_sq k v b hv]

theorem factor_dE : factor v k b true = dE v b := rfl

variable {n : ℕ} {P Q : Space n →ₗ[ℝ] Space n} (d : Planes.Decomposition P Q)
    (w : ℝ) (j : Bool) (x : Word n)

local notation "a" => dA k v b
local notation "c" => dE v b
local notation "σ" => observedLow x d w j v (b.D+4) 1

theorem canonical_simulate (hv : Valid v δ) {t : ℝ} (ht : 3*v.g*(b.D+5) ≤ t) :
    target d w j x v k b a c t =
      simulate σ (fresh d w j v k b a c t) (process d w j x v a c) := by
  obtain ⟨hA,hE⟩ := scalar_margins v k b hv (dA_bound k v b hv) (dE_bound v b hv) ht
  exact target_simulate d w j x v k b hv (dA_pos k v b hv).le (dE_pos v b hv).le hA hE

theorem canonical_info (hv : Valid v δ) (hg : 3*v.g*(b.D+5) ≤ b.d/2) :
    CostLow.info (target d w j x v k b a c (b.d/2)) ≤ CostLow.info σ := by
  rw [canonical_simulate v k b d w j x hv hg]
  exact data_processing _ _ _ (process_meas d w j x v a c)

theorem eventual_info :
    ∀ᶠ g : ℝ in 𝓝[>] 0, ∀ (v : Reference), v.g = g → Valid v δ →
      CostLow.info (target d w j x v k b (dA k v b) (dE v b) (b.d/2)) ≤
      CostLow.info (observedLow x d w j v (b.D+4) 1) := by
  filter_upwards [margin_eventually b] with g hg
  intro r he hv
  exact canonical_info r k b d w j x hv (he.symm ▸ hg)

end Six.DirectSim
