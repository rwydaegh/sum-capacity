import Six.EntranceRealStart
import Six.ResidualAverage

/-! Block moments and the joint divergence at a fixed pair of
posterior classes. All dependence between the direct word's private
and shared components is allowed. -/

noncomputable section
namespace Six.EntranceReal.Pair

open Letters Letters.Channel Letters.Entropy Letters.ShiftLaw
  HeatBlocks Finset Real PilotCharge
open scoped RealInnerProductSpace

variable {ι κ : Type} [Fintype ι] [Fintype κ] {n m : ℕ}
    (e : OrthonormalBasis (Fin n) ℝ (Space n))
    (S : Finset (Fin n)) (h : Fin m ≃ ↥S)
    (p : Law ι) (q : Law κ) (X : ι → Space n) (Y : κ → Space n) (a : ℝ)

def signal (z : ι × κ) := X z.1 + a • Y z.2

theorem private_axis (l : Fin n) (hy : ∀ j, ⟪e l,Y j⟫ = 0) :
    energy e (mix p q) (center (mix p q) (signal X Y a)) l =
      energy e p (center p X) l := by
  have he (i : ι) (j : κ) : ⟪e l,signal X Y a (i,j)⟫ = ⟪e l,X i⟫ := by
    simp [signal,inner_add_right,real_inner_smul_right,hy]
  have hm : ⟪e l,∑ z, (mix p q).prob z • signal X Y a z⟫ =
      ⟪e l,∑ i, p.prob i • X i⟫ := by
    simp only [inner_sum,real_inner_smul_right,Fintype.sum_prod_type,he,mix,
      ← sum_mul,← mul_sum,q.total,mul_one]
  simp only [energy,center,inner_sub_right,hm]
  simp only [Fintype.sum_prod_type,he,mix,
    ← sum_mul,← mul_sum,q.total,mul_one]

theorem private_sum (hy : ∀ l ∈ Sᶜ, ∀ j, ⟪e l,Y j⟫ = 0) :
    (∑ l ∈ Sᶜ, energy e (mix p q) (center (mix p q) (signal X Y a)) l) =
      ∑ l ∈ Sᶜ, energy e p (center p X) l :=
  sum_congr rfl fun l hl => private_axis e p q X Y a l (hy l hl)

theorem shared (Q : Fin n → ℝ) (x g : ℝ)
    (hQ : ∀ l, Q l = if l ∈ S then x*(1+g) else 0) (hg : 0 < g) :
    D e (mix p q) (center (mix p q) (mask e (signal X Y a) S)) Q (fun _ => g) =
      joinedD (fun i => ResidualProject.read e S h (X i))
        (fun j => ResidualProject.read e S h (Y j)) a g (x+g*(1+x)) p q := by
  unfold mask
  rw [ResidualProject.D_mask e S h _ _ Q _ hQ hg]
  simp only [signal,map_add,map_smul,show x*(1+g)+g=x+g*(1+x) by ring,joinedD]

theorem joined_correlation {ρ r g : ℝ} (ha : a^2 = g) (hr : 0 < r) (hd : 0 ≤ ρ)
    (hx : Heat.Correlation p (units (√r) (center p X)) ρ)
    (hy : Heat.Correlation q (units (√r) (center q Y)) ρ) :
    Heat.Correlation (mix p q)
      (units (√((1+g)*r)) (center (mix p q) (signal X Y a))) ρ := by
  have hm : (∑ z, (mix p q).prob z • signal X Y a z) =
      (∑ i, p.prob i • X i) + a • (∑ j, q.prob j • Y j) := by
    rw [Fintype.sum_prod_type]
    simp only [signal,mix,mul_smul,smul_add,sum_add_distrib,← smul_sum,
      ← sum_smul,q.total,p.total,one_smul,smul_comm _ a]
  have he : center (mix p q) (signal X Y a) =
      fun z => center p X z.1 + a • center q Y z.2 := by
    funext z
    rw [center,hm,signal,center,center,smul_sub]
    abel
  rw [he,← ha]
  exact Heat.Correlation.join (ResidualPair.word p X) (ResidualPair.word q Y) a hr hd hx hy

end Six.EntranceReal.Pair
