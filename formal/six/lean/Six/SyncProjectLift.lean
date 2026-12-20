import Six.SyncProject
import Six.SyncJoinResidual
import Six.SyncJoinTest

/-! The weak projection identity is the Hilbert orthogonality identity
on the common two-noise experiment. The prior weights are already in
the norm of the tensor row. -/

noncomputable section
namespace Six.SyncProject

open MeasureTheory ProbabilityTheory Letters Letters.Channel Letters.Entropy
  SyncJoin Sync Real Finset
open scoped RealInnerProductSpace

variable {n : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ]
    (p : Law ι) (q : Law κ) (x : ι → Space n) (z : κ → Space n)
    (K : Fin n → ℝ) (β : ℝ) (h s : Fin n → ℝ)
    (hk : ∀ i, 0 < K i) (hb : 0 ≤ β) (i : Fin n)

local notation "γ" => stdGaussian (Space n)
local notation "γ₂" => Measure.prod (stdGaussian (Space n)) (stdGaussian (Space n))
local notation "U" => sumCenters x z
local notation "V" => (fun j : ι × κ => z (Prod.snd j))
local notation "P" => ShiftLaw.mix p q
local notation "G" => Q P U V K β i (h i) (s i)

include hk hb

theorem joint_pair (f : ι × κ → DoubleNoise n) (g : Space n → ℝ)
    (hg : ∀ j, MemLp (fun r => g (star U K β j + r)) 2 γ)
    (hf : ∀ j, ⇑(f j) =ᵐ[γ₂] fun r => g (sample U K β j r)) :
    ⟪includeRow ι κ n (jointRow p q x z h s i),doubleRow p q f⟫ =
      ∑ j, (P).prob j * ∫ r, G (star U K β j+r) * g (star U K β j+r) ∂γ := by
  let F (j : ι × κ) := includeNoise n (jointError p q x z h s i j)
  have he : includeRow ι κ n (jointRow p q x z h s i) = doubleRow p q F :=
    expand_tensor p q (includeNoise n) (fun u v => jointError p q x z h s i (u,v))
  have hi (j : ι × κ) : ⇑(F j) =ᵐ[γ₂] fun r => residual p q x z h s (U j + r.1) i :=
    includeNoise_ae _ (joint_ae p q x z h s i j)
  rw [he,double_pair p q F f hi hf]
  exact projection p q x z K β h s hk hb i g hg

end Six.SyncProject

namespace Six.SyncJoin.Setup

open MeasureTheory ProbabilityTheory Letters Letters.Channel Sync
open scoped RealInnerProductSpace

variable {n m : ℕ} (s : Setup n m) (lam : ℝ) (X Z : Word (n+m)) (β w : ℝ)

set_option maxHeartbeats 450000 in
theorem joint_lifted (hw : w ∈ s.span) (hb : 0 ≤ β) (i : Fin (n+m)) :
    ⟪includeRow X.I Z.I (n+m) (s.joint lam X Z w i),
      s.lifted lam X Z β w (s.testQ lam X Z β w i)⟫ =
        ‖s.lifted lam X Z β w (s.testQ lam X Z β w i)‖^2 := by
  let g := s.testQ lam X Z β w i
  have hg := s.testQ_lp lam X Z β w i
  change ⟪includeRow X.I Z.I (n+m) (s.joint lam X Z w i),s.lifted lam X Z β w g⟫ =
    ‖s.lifted lam X Z β w g‖^2
  rw [← real_inner_self_eq_norm_sq,s.lifted_pair lam X Z β w g g hw hb hg hg]
  exact SyncProject.joint_pair X.p Z.p (direct (s.run lam) X w) (opposite (s.run lam) Z w)
    (s.directHeat lam w) β (s.firstScale lam w) (s.oppositeHeat lam w)
    (s.positive_direct lam hw) hb i (s.probeEntry lam X Z β w g) g hg
    (s.entry_ae lam X Z β w g hw hb hg)

end Six.SyncJoin.Setup
