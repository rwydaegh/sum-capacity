import Six.ResidualPair

/-! Testing the joint correlation estimate against a function of a
projected reading gives the bound for the common coordinates. -/

noncomputable section
namespace Six.ResidualPair

open Letters.Channel Letters.ShiftLaw Letters.Entropy Real Finset
open MeasureTheory ProbabilityTheory

variable {ι : Type} [Fintype ι] {n m : ℕ} {δ r : ℝ}

/-- The residual of a finite signal under a posterior law. -/
def word (p : Law ι) (V : ι → Space n) : Word n := by
  letI : MeasurableSpace ι := ⊤
  letI : MeasurableSingletonClass ι := ⟨fun _ => trivial⟩
  exact {
    I := ι
    p := p
    X := center p V
    centered := by
      simp only [center,smul_sub,sum_sub_distrib,← sum_smul,p.total,one_smul,sub_self] }

theorem projected_raw (L : Space m →ₗ[ℝ] Space n)
    (hL : MeasurePreserving L (stdGaussian _) (stdGaussian _))
    (p : Law ι) (V : ι → Space m) (hd : 0 < δ)
    (ho : Label.NoGain V (1+δ) p) :
    Heat.Correlation p (fun i => L (V i)) δ := by
  intro f hf h0
  have htest (i : ι) : MemLp (fun z => f (L (V i + z))) 2 (stdGaussian (Space m)) := by
    simp only [map_add]
    exact (hf i).comp_measurePreserving hL
  have he (i : ι) :
      (∫ z, f (L (V i+z)) ∂stdGaussian (Space m)) =
      ∫ z, f (L (V i)+z) ∂stdGaussian (Space n) := by
    simp only [map_add]
    exact hL.hasLaw.integral_comp (hf i).aestronglyMeasurable
  have hn (i : ι) :
      (∫ z, ‖f (L (V i+z))‖^2 ∂stdGaussian (Space m)) =
      ∫ z, ‖f (L (V i)+z)‖^2 ∂stdGaussian (Space n) := by
    simp only [map_add]
    exact hL.hasLaw.integral_comp (hf i).norm.integrable_sq.aestronglyMeasurable
  have hm : (∑ i, p.prob i • ∫ z, f (L (V i+z)) ∂stdGaussian (Space m)) = 0 := by
    simp only [he]
    exact h0
  have h := ho.dual (by linarith) (fun y => f (L y)) htest hm
  simp only [he, hn, add_sub_cancel_left] at h
  exact h.trans (mul_le_mul_of_nonneg_right (div_le_self hd.le (by linarith))
    (sum_nonneg fun i _ => mul_nonneg (p.nonneg i) (integral_nonneg fun _ => sq_nonneg _)))

theorem projected (L : Space m →ₗ[ℝ] Space n)
    (hL : MeasurePreserving L (stdGaussian _) (stdGaussian _))
    (p : Law ι) (V : ι → Space m) (hd : 0 < δ)
    (ho : Label.NoGain (units (√r) V) (1+δ) p) :
    Heat.Correlation (word p (fun i => L (V i))).p
      (units (√r) (word p (fun i => L (V i))).X) δ := by
  let μ := ∑ i, p.prob i • V i
  have he : units (√r) (word p (fun i => L (V i))).X =
      fun i : ι => L (units (√r) V i - (√r)⁻¹ • μ) := by
    funext i
    simp only [word,units,center,μ,map_sub,map_sum,map_smul,smul_sub]
  rw [he]
  exact projected_raw L hL p _ hd (ho.translate ((√r)⁻¹ • μ))

end Six.ResidualPair
