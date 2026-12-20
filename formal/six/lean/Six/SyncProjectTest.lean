import Six.SyncProjectRegression
import Six.SyncProjectNoise

/-! Regression through the extra heat step. The new reading depends
only on the old reading and a fresh Gaussian, so the first regression
can be undone before rotating the added noise. -/

noncomputable section
namespace Six.SyncProject

open MeasureTheory ProbabilityTheory Letters Letters.Channel Letters.Entropy
  SyncJoin FineRotation MMSE Real Finset

variable {n : ℕ} {ι κ : Type}

local notation "γ" => stdGaussian (Space n)
local notation "γ₂" => Measure.prod (stdGaussian (Space n)) (stdGaussian (Space n))

def read (K : Fin n → ℝ) (β : ℝ) (y t : Space n) :=
  diag (axes n) (a K β) y + diag (axes n) (b K β) t

theorem read_sample (U : ι → Space n) (K : Fin n → ℝ) (β : ℝ)
    (j : ι) (z : Space n × Space n) :
    read K β (U j + z.1) z.2 = sample U K β j z := by
  rw [read,map_add,add_assoc]
  rfl

variable [Fintype ι] [Fintype κ] (p : Law ι) (q : Law κ)
    (U : ι → Space n) (K : Fin n → ℝ) (β : ℝ)
    (hk : ∀ i, 0 < K i) (hb : 0 ≤ β)

include hk hb

theorem replace_estimate (f : ι → ℝ) (g : Space n → ℝ)
    (hg : ∀ j, MemLp (fun z => g (star U K β j + z)) 2 γ) :
    (∑ j, p.prob j * ∫ z, estimate p U f (U j + z.1) * g (sample U K β j z) ∂γ₂) =
      ∑ j, p.prob j * ∫ z, f j * g (star U K β j + z) ∂γ := by
  have hi (j : ι) : MemLp (fun z => g (read K β (U j + z.1) z.2)) 2 γ₂ := by
    simp_rw [read_sample]
    exact sample_lp U K β hk hb j (hg j)
  have he := transfer_extra p U f (fun y t => g (read K β y t)) hi
  simp only [read_sample] at he
  refine he.trans (sum_congr rfl fun j _ => ?_)
  rw [integral_const_mul,integral_const_mul,
    sample_integral U K β hk hb j g (hg j).aestronglyMeasurable]

omit [Fintype ι] in
theorem coordinate_product (i : Fin n) (j : ι) (g : Space n → ℝ)
    (hg : MemLp (fun z => g (star U K β j + z)) 2 γ) :
    (∫ z, (U j + z.1) i * g (sample U K β j z) ∂γ₂) =
      ∫ z, (U j i + a K β i * z i) * g (star U K β j + z) ∂γ := by
  have hu := sample_lp U K β hk hb j hg
  have hv : MemLp (fun z : Space n => z i) 2 γ :=
    IsGaussian.memLp_two_id.continuousLinearMap_comp
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => ℝ) i)
  have h₁ : Integrable (fun z => U j i * g (sample U K β j z)) γ₂ :=
    (hu.integrable (by simp)).const_mul _
  have h₂ : Integrable (fun z => z.1 i * g (sample U K β j z)) γ₂ :=
    (hv.comp_fst γ).integrable_mul hu
  have h₃ : Integrable (fun z => U j i * g (star U K β j + z)) γ :=
    (hg.integrable (by simp)).const_mul _
  have h₄ : Integrable (fun z => a K β i * z i * g (star U K β j + z)) γ :=
    (hv.const_smul (a K β i)).integrable_mul hg
  simp only [PiLp.add_apply,add_mul]
  rw [integral_add h₁ h₂,integral_add h₃ h₄,integral_const_mul,integral_const_mul,
    sample_integral U K β hk hb j g hg.aestronglyMeasurable]
  exact congrArg (_ + ·) (rotate_integral K β hk hb i hg)

theorem opposite_projection (x : ι → Space n) (z : κ → Space n)
    (f : κ → ℝ) (g : Space n → ℝ)
    (hg : ∀ j, MemLp (fun r => g (star (Sync.sumCenters x z) K β j + r)) 2 γ) :
    (∑ j, (ShiftLaw.mix p q).prob j * ∫ r, estimate q z f (z j.2 + r.1) *
      g (sample (Sync.sumCenters x z) K β j r) ∂γ₂) =
    ∑ j, (ShiftLaw.mix p q).prob j * ∫ r,
      estimate (ShiftLaw.mix p q) (star (Sync.sumCenters x z) K β)
        (fun j => f j.2) (star (Sync.sumCenters x z) K β j + r) *
        g (star (Sync.sumCenters x z) K β j + r) ∂γ := by
  let W := Sync.sumCenters x z
  rw [transfer (ShiftLaw.mix p q) (star (Sync.sumCenters x z) K β) (fun j => f j.2) g hg]
  have hs (i : ι) (j : κ) (r : Space n × Space n) :
      read K β (x i + (z j + r.1)) r.2 = sample W K β (i,j) r := by
    rw [← add_assoc]
    exact read_sample W K β (i,j) r
  simp only [ShiftLaw.mix,Fintype.sum_prod_type,mul_assoc,← mul_sum]
  refine sum_congr rfl fun i _ => congrArg (p.prob i * ·) ?_
  have hi (j : κ) : MemLp (fun r => g (read K β (x i + (z j + r.1)) r.2)) 2 γ₂ := by
    simp_rw [hs]
    exact sample_lp W K β hk hb (i,j) (hg (i,j))
  have he := transfer_extra q z f (fun y t => g (read K β (x i+y) t)) hi
  simp only [hs] at he
  refine he.trans (sum_congr rfl fun j _ => ?_)
  rw [integral_const_mul,integral_const_mul]
  exact congrArg (fun t => q.prob j * (f j * t))
    (sample_integral W K β hk hb (i,j) g (hg (i,j)).aestronglyMeasurable)

end Six.SyncProject
