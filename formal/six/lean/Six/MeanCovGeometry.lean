import Six.DirectSimFrame
import Six.CrossWeakScales
import Six.FrameCov

/-! Parseval bounds the mixed moments of either low block and the
scaled high signal by the off-diagonal covariance in the new frame. -/

noncomputable section
namespace Six.MeanCov

open Letters.Channel MeasureTheory Real FrameCov Frames FrameLabel Finset Comparison
  DirectSim CrossWeak TerminalRows PilotCharge
open scoped Classical RealInnerProductSpace

section Estimate
variable {n : ℕ} (x : Word n) (g : ℝ)
    {ι κ : Type} [Fintype ι] [Fintype κ]
    (e : OrthonormalBasis ι ℝ (Space n)) (S : Finset ι)
    (f : OrthonormalBasis κ ℝ (Space n)) (T : Finset κ)
    (P : Space n →ₗ[ℝ] Space n)

theorem proj_sum (hP : P.IsSymmetric) (hs : ∀ i ∈ S, P (e i) = e i) (z : Space n) :
    (∑ i : Fin (Fintype.card S), (g * ⟪e ((Fintype.equivFin S).symm i).val,x.cov z⟫)^2) ≤
      ‖P (sigma x g z)‖^2 := by
  let y := P (sigma x g z)
  have he (i : Fin (Fintype.card S)) :
      g * ⟪e ((Fintype.equivFin S).symm i).val,x.cov z⟫ = project e S y i := by
    let j := (Fintype.equivFin S).symm i
    change g * ⟪e j.val,x.cov z⟫ = ⟪e j.val,P (sigma x g z)⟫
    rw [← hP,hs _ j.property,sigma_inner]
  simp_rw [he]
  change _ ≤ ‖y‖^2
  rw [← EuclideanSpace.real_norm_sq_eq,project_energy,← e.sum_sq_inner_right y]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _

theorem geometry (hP : P.IsSymmetric) (hs : ∀ i ∈ S, P (e i) = e i)
    (ht : ∀ i ∈ T, P (f i) = 0)
    (a : Fin (Fintype.card T) → ℝ) (ha : ∀ i, (a i)^2 ≤ 3*g) (hg : 0 ≤ g) :
    g * (∑ i : Fin (Fintype.card S), ∑ j : Fin (Fintype.card T),
      (a j * ⟪e ((Fintype.equivFin S).symm i).val,
        x.cov (f ((Fintype.equivFin T).symm j).val)⟫)^2) ≤ 3 * crossSq x g P f := by
  rw [sum_comm,mul_sum]
  let F := fun j => ‖P (sigma x g (f j - P (f j)))‖^2
  have hh : (∑ j : Fin (Fintype.card T), F ((Fintype.equivFin T).symm j).val) ≤
      crossSq x g P f := by
    rw [← Equiv.sum_comp (Fintype.equivFin T) (fun i => F ((Fintype.equivFin T).symm i).val)]
    simp only [Equiv.symm_apply_apply]
    refine (T.sum_attach F).trans_le ?_
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 3))
  rw [mul_sum]
  refine sum_le_sum fun j _ => ?_
  let k := (Fintype.equivFin T).symm j
  have hh' := proj_sum x g e S P hP hs (f k.val)
  unfold F
  rw [ht _ k.property,sub_zero]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hh' (by norm_num : (0:ℝ) ≤ 3))
  rw [mul_sum,mul_sum]
  refine sum_le_sum fun i _ => ?_
  have h (z : ℝ) : g * (a j * z)^2 ≤ 3 * (g*z)^2 := by
    rw [mul_pow,mul_pow]
    linear_combination g*z^2 * ha j
  exact h _
end Estimate

variable {n : ℕ} (x : Word n) {P Q : Space n →ₗ[ℝ] Space n} (d : Planes.Decomposition P Q)
    (w : ℝ) (j : Bool) (v : Reference) (k : Constants) (b : Heats)

def lowProj := if j then Q else newLow d w

theorem low_axis (i : d.Index) (hi : i ∉ parts d w (!j)) :
    lowProj d w j (FrameLabel.direct d w (!j) i) = FrameLabel.direct d w (!j) i := by
  cases j
  · have hn : newLow d w (first d w i) ≠ 0 := by
      simpa [parts,Frames.tag] using hi
    exact (first_eigen d w i).resolve_left hn
  · have hn : Q (Frames.second d (Frames.partner d w i)) ≠ 0 := by
      simpa [parts,Frames.tag] using hi
    rw [Bool.not_true,FrameCleanRef.direct_false]
    exact (second_eigen d _).resolve_left hn

theorem high_axis (i : d.Index) (hi : i ∈ parts d w (!j)) :
    lowProj d w j (FrameLabel.direct d w (!j) i) = 0 := by
  cases j
  · have he : newLow d w (first d w i) = 0 := by simpa [parts,Frames.tag] using hi
    exact he
  · rw [Bool.not_true,FrameCleanRef.direct_false]
    change Q (Frames.second d (Frames.partner d w i)) = 0
    simpa [parts,Frames.tag] using hi

theorem weak_low (i : d.Index) (hi : i ∈ weak d w j) :
    lowProj d w j (FrameLabel.direct d w (!j) i) = FrameLabel.direct d w (!j) i :=
  low_axis d w j i (disjoint_left.mp (weak_disjoint d w j) hi)

theorem pilot_low : ∀ i ∈ lowSet x d w j v, lowProj d w j
    (terminalAxes x (design d w j x v) i) = terminalAxes x (design d w j x v) i := by
  intro i hi
  obtain ⟨l,hl,he⟩ := common_low d w j x v i hi
  rw [he]
  apply low_axis
  rw [parts,mem_filter,hl]
  cases j <;> simp

theorem scale_bound {δ : ℝ} (hv : Valid v δ) (i : Fin (Fintype.card (parts d w (!j)))) :
    (DirectSim.scale d w j (dA k v b) (dE v b) i)^2 ≤ 3*v.g := by
  unfold DirectSim.scale
  split
  · exact dE_bound v b hv
  · exact dA_bound k v b hv

end Six.MeanCov
