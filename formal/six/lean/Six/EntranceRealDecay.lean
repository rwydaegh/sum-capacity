import Six.EntranceRealRows

/-! Divergence after the short increase in noise. At the original
two labels the joined observation uses the common heat (1+g)r. In the
extra information term only the weakly interfering signal is observed. -/

noncomputable section
namespace Six.EntranceReal.Classes

open MeasureTheory Filter HeatBlocks FineDiagonal Letters Letters.Entropy
  Letters.ShiftLaw Comparison Comparison.TwoRows Finset Set Real

variable {ι κ E Ω : Type} [Fintype ι] [Fintype κ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace Ω] (a : Classes ι κ E Ω)
    (k : Constants) (v : Reference) (b : Heats)
    (m : Smoothing k b) {δ u : ℝ} (hv : Valid v δ) (hg : 5*v.g ≤ b.η₀)
    {r ρ : ℝ}

include hv hg m in
theorem coarse_decay (hr : 0 < r) (hr' : 8*r ≤ b.η₀)
    (hρ : 0 ≤ ρ) (hd : ρ ≤ 1) (hs : 18*v.g ≤ ρ*r)
    (hc : ∀ᵐ w ∂a.μ, Heat.Correlation (a.q w) (units (√((1+v.g)*r)) (a.X w)) ρ)
    (hu : u ∈ Icc b.ell (1-b.η₀)) :
    a.coarse k v b u ≤ 96/r * ρ * v.g * a.coarse k v b 1 := by
  have hR : r ≤ (1+v.g)*r := by linarith only [mul_pos hv.hg hr]
  have hT (i : κ) : (1+v.g)*r ≤ a.S k v b u i := by
    unfold S
    linarith only [hr', mul_le_mul_of_nonneg_right (show v.g ≤ 1 by linarith only [hv.hg']) hr.le,
      late_heat k v b m hv hg hu (a.row i),(initial_bounds k v b m hv (a.row i)).1]
  have hz : ∀ᵐ w ∂a.μ, ∑ i, (a.q w).prob i • a.X w i = 0 := by
    refine ae_of_all _ fun w => ?_
    simp only [X,smul_sub,sum_sub_distrib,← sum_smul,(a.q w).total,one_smul,sub_self]
  have he (w : Ω) : centers a.e (a.X w) (fun _ => (1+v.g)*r) =
      units (√((1+v.g)*r)) (a.X w) := by
    funext i
    exact FineRotation.diag_const _ _ _
  have hS (i : κ) : 0 < a.S k v b 1 i ∧ a.S k v b 1 i ≤ v.g := by
    unfold S
    rw [variance_one]
    exact initial_bounds k v b m hv _
  have h := conditional_decay a.e (a.Q v) (a.S k v b 1) (a.S k v b u)
    a.μ a.q a.X (fun _ => (1+v.g)*r) (by norm_num : (0:ℝ) ≤ 6) hv.hg hr hd
    (by linarith only [hs]) (a.offset_nonneg v hv) (fun i => (offset_bounds v hv (a.row i)).2)
    (fun i => (hS i).1) (fun i => by linarith only [(hS i).2,hv.hg])
    (fun _ => hR) hT hρ le_rfl hz (by simp_rw [he]; exact hc)
    (a.regular_coarse v _) (a.regular_coarse v _).aestronglyMeasurable
  simpa only [coarse, cost, show (16:ℝ)*6 = 96 by norm_num] using h.2

include hv hg m in
theorem late_noise (hu : u ∈ Icc b.ell (1-b.η₀)) :
    b.η₀/(4*v.g) ≤ variance k v b u true / v.g := by
  rw [← div_div]
  exact div_le_div_of_nonneg_right
    (by linarith only [late_heat k v b m hv hg hu true,(initial_bounds k v b m hv true).1]) hv.hg.le

end Six.EntranceReal.Classes
