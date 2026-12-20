import Six.ResidualAverage

/-! Insert a shared reading into the other sender's residual space.
The unused coordinates are filled with independent Gaussian noise,
so maximal correlation cannot increase. -/

noncomputable section
namespace Six.EntranceReal.Padding

open MeasureTheory ProbabilityTheory Letters Letters.Channel Letters.Entropy
  Letters.ShiftLaw Finset Real ResidualProject
open scoped RealInnerProductSpace

variable {n m l : ℕ} (e : OrthonormalBasis (Fin n) ℝ (Space n))
    (S : Finset (Fin n)) (h : Fin m ≃ ↥S)

def pad : Space m →ₗ[ℝ] Space n where
  toFun x := ∑ j, x j • e (h j).val
  map_add' x y := by simp [add_smul,sum_add_distrib]
  map_smul' b x := by simp [smul_sum,mul_smul]

theorem private_zero (j : Fin n) (hj : j ∉ S) (x : Space m) :
    ⟪e j,pad e S h x⟫ = 0 := by
  change ⟪e j,∑ i, x i • e (h i).val⟫ = _
  rw [inner_sum]
  refine sum_eq_zero fun i _ => ?_
  have hi : j ≠ (h i).val := by rintro rfl; exact hj (h i).property
  rw [real_inner_smul_right,e.inner_eq_ite,ite_eq_right hi,mul_zero]

theorem read_pad (x : Space m) : read e S h (pad e S h x) = x := by
  ext i
  change ⟪e (h i).val,∑ j, x j • e (h j).val⟫ = x i
  rw [inner_sum,sum_eq_single i]
  · rw [real_inner_smul_right,e.inner_eq_ite,ite_eq_left rfl,mul_one]
  · intro j _ hj
    have hh : (h i).val ≠ (h j).val := fun he => hj (h.injective (Subtype.ext he)).symm
    rw [real_inner_smul_right,e.inner_eq_ite,ite_eq_right hh,mul_zero]
  · simp

theorem pad_read (x : Space n) :
    pad e S h (read e S h x) = FineRotation.diag e (fun i => if i ∈ S then 1 else 0) x := by
  apply e.repr.injective
  ext i
  rw [OrthonormalBasis.repr_apply_apply,OrthonormalBasis.repr_apply_apply,FineRotation.diag_inner]
  by_cases hi : i ∈ S
  · rw [ite_eq_left hi, one_mul]
    obtain ⟨j,hj⟩ := h.surjective ⟨i,hi⟩
    have he := congrArg (fun z : Space m => z j) (read_pad e S h (read e S h x))
    change ⟪e (h j).val,_⟫ = ⟪e (h j).val,_⟫ at he
    rwa [hj] at he
  · rw [ite_eq_right hi,zero_mul,private_zero e S h i hi]

def rest := FineRotation.diag e (fun i => if i ∈ S then 0 else 1)

set_option maxHeartbeats 580000 in
theorem padded_law (L : Space l →ₗ[ℝ] Space m)
    (hL : MeasurePreserving L (stdGaussian _) (stdGaussian _))
    (hR : MeasurePreserving (read e S h) (stdGaussian _) (stdGaussian _)) :
    HasLaw (fun z : Space l × Space n => pad e S h (L z.1) + rest e S z.2)
      (stdGaussian (Space n)) ((stdGaussian (Space l)).prod (stdGaussian (Space n))) := by
  let G (z : Space m × Space n) := pad e S h z.1 + rest e S z.2
  have hm : Measurable G := by unfold G; fun_prop
  have ho : HasLaw G (stdGaussian (Space n))
      ((stdGaussian (Space m)).prod (stdGaussian (Space n))) := by
    refine ⟨hm.aemeasurable,?_⟩
    have hp := hR.prod (MeasurePreserving.id (stdGaussian (Space n)))
    rw [← hp.map_eq,Measure.map_map hm hp.measurable]
    have he : G ∘ Prod.map (read e S h) id =
        FineRotation.mix e (fun i => if i ∈ S then 1 else 0)
          (fun i => if i ∈ S then 0 else 1) := by
      funext z
      exact congrArg (· + rest e S z.2) (pad_read e S h z.1)
    rw [he]
    exact (FineRotation.mix_law e (a := fun i => if i ∈ S then 1 else 0)
      (b := fun i => if i ∈ S then 0 else 1) (fun i => by split <;> norm_num)).map_eq
  exact ho.fun_comp (hL.prod (MeasurePreserving.id (stdGaussian (Space n)))).hasLaw

private theorem average {f : Space l × Space n → Space n}
    (hf : MemLp f 2 ((stdGaussian (Space l)).prod (stdGaussian (Space n)))) :
    MemLp (fun z => ∫ w, f (z,w) ∂stdGaussian (Space n)) 2 (stdGaussian (Space l)) ∧
    (∫ z, ‖∫ w, f (z,w) ∂stdGaussian (Space n)‖^2 ∂stdGaussian (Space l)) ≤
      ∫ p, ‖f p‖^2 ∂(stdGaussian (Space l)).prod (stdGaussian (Space n)) := by
  have hm := hf.aestronglyMeasurable.integral_prod_right'
  have hi := hf.norm.integrable_sq
  have he : ∀ᵐ z ∂stdGaussian (Space l), ‖∫ w, f (z,w) ∂stdGaussian (Space n)‖^2 ≤
      ∫ w, ‖f (z,w)‖^2 ∂stdGaussian (Space n) := by
    filter_upwards [hi.prod_right_ae,(hf.integrable (by simp)).prod_right_ae] with z hz hz'
    let X := fun w => ‖f (z,w)‖
    have hx : MemLp X 2 (stdGaussian (Space n)) :=
      (memLp_two_iff_integrable_sq hz'.norm.aestronglyMeasurable).mpr hz
    have hv := variance_nonneg X (stdGaussian (Space n))
    rw [variance_eq_sub hx] at hv
    exact (pow_le_pow_left₀ (norm_nonneg _) (norm_integral_le_integral_norm _) 2).trans
      (sub_nonneg.mp hv)
  have hj := hi.integral_prod_left.mono' (hm.norm.pow 2) (he.mono fun z hz => by
    rw [Pi.pow_apply,Real.norm_of_nonneg (sq_nonneg _)]
    exact hz)
  refine ⟨(memLp_two_iff_integrable_sq_norm hm).mpr hj,?_⟩
  rw [integral_prod _ hi]
  exact integral_mono_ae hj hi.integral_prod_left he

variable {ι : Type} [Fintype ι] (p : Law ι) (V : ι → Space l) {ρ : ℝ}

set_option maxHeartbeats 650000 in
theorem correlation (L : Space l →ₗ[ℝ] Space m)
    (hL : MeasurePreserving L (stdGaussian _) (stdGaussian _))
    (hR : MeasurePreserving (read e S h) (stdGaussian _) (stdGaussian _))
    (hd : 0 < ρ) (ho : Label.NoGain V (1+ρ) p) :
    Heat.Correlation p (fun i => pad e S h (L (V i))) ρ := by
  intro f hf h0
  let g (x : Space l) := ∫ w, f (pad e S h (L x) + rest e S w) ∂stdGaussian (Space n)
  let Y (i : ι) (z : Space l × Space n) := f (pad e S h (L (V i+z.1)) + rest e S z.2)
  have hLaw := padded_law e S h L hL hR
  have hy (i) : MemLp (Y i) 2 ((stdGaussian (Space l)).prod (stdGaussian (Space n))) := by
    simp only [Y,map_add,add_assoc]
    exact hLaw.memLp_comp (hf i)
  have ht (i) : MemLp (fun z => g (V i+z)) 2 (stdGaussian (Space l)) :=
    (average (hy i)).1
  have he (i) : (∫ z, g (V i+z) ∂stdGaussian (Space l)) =
      ∫ z, f (pad e S h (L (V i))+z) ∂stdGaussian (Space n) := by
    refine (integral_prod _ ((hy i).integrable (by simp))).symm.trans ?_
    simp only [Y,map_add,add_assoc]
    exact hLaw.integral_comp (hf i).aestronglyMeasurable
  have hn (i) : (∫ z, ‖g (V i+z)‖^2 ∂stdGaussian (Space l)) ≤
      ∫ z, ‖f (pad e S h (L (V i))+z)‖^2 ∂stdGaussian (Space n) := by
    refine (average (hy i)).2.trans_eq ?_
    simp only [Y,map_add,add_assoc]
    exact hLaw.integral_comp (hf i).norm.integrable_sq.aestronglyMeasurable
  have hh := ho.dual (by linarith) g ht (by simp_rw [he]; exact h0)
  simp_rw [he,add_sub_cancel_left] at hh
  exact hh.trans (mul_le_mul (div_le_self hd.le (by linarith))
    (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hn i) (p.nonneg i))
    (sum_nonneg fun i _ => mul_nonneg (p.nonneg i) (integral_nonneg fun _ => sq_nonneg _)) hd.le)

end Six.EntranceReal.Padding
