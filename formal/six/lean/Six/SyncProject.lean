import Six.SyncProjectTest
import Six.SyncProjectReduction

/-! The projection identity for the synchronized residual, in weak
form against every square-integrable test of the heated reading.
The test can couple all coordinates of the reading. -/

noncomputable section
namespace Six.SyncProject

open MeasureTheory ProbabilityTheory Letters Letters.Channel Letters.Entropy
  SyncJoin MMSE Real Finset

variable {n : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ]

local notation "γ" => stdGaussian (Space n)
local notation "γ₂" => Measure.prod (stdGaussian (Space n)) (stdGaussian (Space n))

set_option maxHeartbeats 450000 in
theorem linear_projection (p : Law ι) (U : ι → Space n) (K : Fin n → ℝ)
    (β : ℝ) (hk : ∀ i, 0 < K i) (hb : 0 ≤ β) (i : Fin n)
    (f : ι → ℝ) (g : Space n → ℝ)
    (hg : ∀ j, MemLp (fun r => g (star U K β j + r)) 2 γ) :
    (∑ j, p.prob j * ∫ r, ((U j + r.1) i - estimate p U f (U j + r.1)) *
      g (sample U K β j r) ∂γ₂) =
    ∑ j, p.prob j * ∫ r, (a K β i * (star U K β j + r) i -
      estimate p (star U K β) (adjust U f i (a K β i)) (star U K β j + r)) *
        g (star U K β j + r) ∂γ := by
  let V := star U K β
  let F := adjust U f i (a K β i)
  have he (j : ι) (r : Space n) :
      a K β i * (V j + r) i - F j = U j i + a K β i * r i - f j := by
    simp only [V,F,adjust,PiLp.add_apply,star_apply]
    ring
  have h₁ (j : ι) : Integrable (fun r => (U j + r.1) i * g (sample U K β j r)) γ₂ :=
    ((coord_lp (U j) i).comp_fst γ).integrable_mul (sample_lp U K β hk hb j (hg j))
  have h₂ (j : ι) : Integrable (fun r => estimate p U f (U j+r.1) * g (sample U K β j r)) γ₂ :=
    ((estimate_lp p U f j).comp_fst γ).integrable_mul (sample_lp U K β hk hb j (hg j))
  have h₃ (j : ι) : Integrable (fun r => a K β i * (V j+r) i * g (V j+r)) γ :=
    ((coord_lp (V j) i).const_smul (a K β i)).integrable_mul (hg j)
  have h₄ (j : ι) : Integrable (fun r => estimate p V F (V j+r) * g (V j+r)) γ :=
    (estimate_lp p V F j).integrable_mul (hg j)
  change _ = ∑ j, p.prob j * ∫ r, (a K β i * (V j+r) i - estimate p V F (V j+r)) *
    g (V j+r) ∂γ
  simp only [sub_mul,fun j => integral_sub (h₁ j) (h₂ j),fun j => integral_sub (h₃ j) (h₄ j),
    mul_sub,sum_sub_distrib]
  rw [replace_estimate p U K β hk hb f g hg,transfer p V F g hg]
  rw [← sum_sub_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  have hi : Integrable (fun r => (U j i + a K β i * r i) * g (V j+r)) γ := by
    have hr : MemLp (fun r : Space n => r i) 2 γ :=
      IsGaussian.memLp_two_id.continuousLinearMap_comp
        (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => ℝ) i)
    exact ((memLp_const (U j i)).add (hr.const_smul (a K β i))).integrable_mul (hg j)
  have hj (c : ℝ) : Integrable (fun r => c * g (V j+r)) γ :=
    ((hg j).integrable (by simp)).const_mul _
  rw [← mul_sub,← mul_sub,coordinate_product U K β hk hb i j g (hg j)]
  refine congrArg (p.prob j * ·) ?_
  erw [← integral_sub hi (hj (f j)),← integral_sub (h₃ j) (hj (F j))]
  exact integral_congr_ae (ae_of_all _ fun r => by
    dsimp only
    rw [← sub_mul,← sub_mul,he])

theorem projection (p : Law ι) (q : Law κ) (x : ι → Space n) (z : κ → Space n)
    (K : Fin n → ℝ) (β : ℝ) (h s : Fin n → ℝ)
    (hk : ∀ i, 0 < K i) (hb : 0 ≤ β) (i : Fin n) (g : Space n → ℝ)
    (hg : ∀ j, MemLp (fun r => g (star (Sync.sumCenters x z) K β j + r)) 2 γ) :
    (∑ j, (ShiftLaw.mix p q).prob j * ∫ r,
      Sync.residual p q x z h s (Sync.sumCenters x z j + r.1) i *
        g (sample (Sync.sumCenters x z) K β j r) ∂γ₂) =
    ∑ j, (ShiftLaw.mix p q).prob j * ∫ r,
      Q (ShiftLaw.mix p q) (Sync.sumCenters x z) (fun j => z j.2) K β i (h i) (s i)
        (star (Sync.sumCenters x z) K β j + r) *
        g (star (Sync.sumCenters x z) K β j + r) ∂γ := by
  simp_rw [residual_eq,Q_eq (ShiftLaw.mix p q) (Sync.sumCenters x z)
    (fun j => z j.2) K β i (h i) (s i) hk hb]
  exact linear_projection (ShiftLaw.mix p q) (Sync.sumCenters x z) K β hk hb i
    (weighted (Sync.sumCenters x z) (fun j => z j.2) i (h i) (s i)) g hg

end Six.SyncProject
