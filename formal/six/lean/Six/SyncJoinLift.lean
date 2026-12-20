import Six.SyncJoinExperiment

/-! Isometrically include the shared-noise experiment in the
experiment with an independent probe noise. No averaging of the
projected vector is needed in the squared norm or its pairing. -/

noncomputable section
namespace Six.SyncJoin
open MeasureTheory ProbabilityTheory Letters Letters.Channel Letters.Entropy
  Letters.ShiftLaw Real Finset Filter
open scoped RealInnerProductSpace

section Abstract
variable {E F ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [Fintype ι]

def expand (ι : Type) [Fintype ι] (L : E →ₗᵢ[ℝ] F) : Block ι E →ₗᵢ[ℝ] Block ι F where
  toFun x := Block.rows (fun i => L (x i))
  map_add' x y := by
    apply PiLp.ext
    intro i
    exact map_add L (x i) (y i)
  map_smul' c x := by
    apply PiLp.ext
    intro i
    exact map_smul L c (x i)
  norm_map' x := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    change ‖Block.rows (fun i => L (x i))‖^2 = ‖x‖^2
    rw [Block.rows_energy,PiLp.norm_sq_eq_of_L2]
    exact sum_congr rfl fun i _ => congrArg (· ^ 2) (L.norm_map (x i))

theorem expand_apply (L : E →ₗᵢ[ℝ] F) (x : Block ι E) (i : ι) :
    expand ι L x i = L (x i) := rfl

variable {κ : Type} [Fintype κ] (p : Law ι) (q : Law κ)

theorem expand_tensor (L : E →ₗᵢ[ℝ] F) (x : ι → κ → E) :
    expand (ι × κ) L (Block.tensor p q x) = Block.tensor p q (fun a b => L (x a b)) := by
  apply PiLp.ext
  intro i
  exact map_smul L (√(p.prob i.1 * q.prob i.2)) (x i.1 i.2)

end Abstract

abbrev DoubleNoise (n : ℕ) :=
  Lp ℝ 2 ((stdGaussian (Space n)).prod (stdGaussian (Space n)))

abbrev DoubleRow (ι κ : Type) (n : ℕ) := Block (ι × κ) (DoubleNoise n)

def includeNoise (n : ℕ) : Noise n →ₗᵢ[ℝ] DoubleNoise n :=
  Lp.compMeasurePreservingₗᵢ ℝ Prod.fst measurePreserving_fst

variable {n : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ]

def includeRow (ι κ : Type) [Fintype ι] [Fintype κ] (n : ℕ) :
    Block (ι × κ) (Noise n) →ₗᵢ[ℝ] DoubleRow ι κ n :=
  expand _ (includeNoise n)

def includeField (X Z : Word n) : Field X Z →ₗᵢ[ℝ] Setup.Augmented X Z :=
  expand _ (includeRow X.I Z.I n)

theorem includeField_apply (X Z : Word n) (v : Field X Z) (i) :
    includeField X Z v i = includeRow X.I Z.I n (v i) := rfl

local notation "γ" => stdGaussian (Space n)
local notation "δ" => Measure.prod (stdGaussian (Space n)) (stdGaussian (Space n))

theorem includeNoise_ae (g : Noise n) {f : Space n → ℝ} (hf : ⇑g =ᵐ[γ] f) :
    ⇑(includeNoise n g) =ᵐ[δ] fun z => f z.1 :=
  (Lp.coeFn_compMeasurePreserving g measurePreserving_fst).trans
    (measurePreserving_fst.quasiMeasurePreserving.ae_eq_comp hf)

theorem double_inner {X Y : DoubleNoise n} {F G : Space n × Space n → ℝ}
    (hx : ⇑X =ᵐ[δ] F) (hy : ⇑Y =ᵐ[δ] G) :
    ⟪X,Y⟫ = ∫ z, F z * G z ∂δ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hx,hy] with z h₁ h₂
  rw [h₁,h₂,Real.inner_apply,mul_comm]

variable (p : Law ι) (q : Law κ)

def doubleRow (f : ι × κ → DoubleNoise n) : DoubleRow ι κ n :=
  Block.tensor p q (fun a b => f (a,b))

theorem double_pair (f g : ι × κ → DoubleNoise n) {F G : ι × κ → Space n × Space n → ℝ}
    (hf : ∀ j, ⇑(f j) =ᵐ[δ] F j) (hg : ∀ j, ⇑(g j) =ᵐ[δ] G j) :
    ⟪doubleRow p q f,doubleRow p q g⟫ =
      ∑ j, (mix p q).prob j * ∫ z, F j z * G j z ∂δ := by
  rw [doubleRow,doubleRow,Block.tensor_inner,Fintype.sum_prod_type]
  simp only [mix,mul_sum,mul_assoc,fun j => double_inner (hf j) (hg j)]

theorem double_norm (f : ι × κ → DoubleNoise n) {F : ι × κ → Space n × Space n → ℝ}
    (hf : ∀ j, ⇑(f j) =ᵐ[δ] F j) :
    ‖doubleRow p q f‖^2 = ∑ j, (mix p q).prob j * ∫ z, F j z ^ 2 ∂δ := by
  rw [← real_inner_self_eq_norm_sq,double_pair p q f f hf hf]
  simp only [sq]

end Six.SyncJoin
