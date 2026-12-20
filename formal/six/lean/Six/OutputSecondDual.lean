import Six.FineRotation
import Six.OutputSecondGaussian

/-! A Gaussian coordinate can be separated from any other linear
observation by checking only the dual norms. The residual observation
need not have a nonsingular covariance. -/

noncomputable section
namespace Six.OutputSecond
open Letters.Channel GaussianInputs MeasureTheory ProbabilityTheory InformationTheory Real WithLp
open scoped ENNReal RealInnerProductSpace

variable {b h m : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
local notation "D" => Space b × Space h
local notation "γ" => Measure.prod (stdGaussian (Space b)) (stdGaussian (Space h))

private theorem pair_characteristic {f : D → E} (hf : Measurable f)
    (u : E) (x : Space b) (y : Space h)
    (he : ∀ z, ⟪f z,u⟫ = ⟪z.1,x⟫ + ⟪z.2,y⟫) :
    charFun ((γ).map f) u = Complex.exp (-((‖x‖^2 + ‖y‖^2 : ℝ) : ℂ)/2) := by
  let v : WithLp 2 D := toLp 2 (x,y)
  have ht : Measurable (toLp 2 : D → WithLp 2 D) := (MeasurableEquiv.toLp 2 D).measurable
  calc
    _ = charFun ((γ).map (toLp 2)) v := by
      rw [charFun_apply,charFun_apply,integral_map hf.aemeasurable (by fun_prop),
        integral_map ht.aemeasurable (by fun_prop)]
      exact integral_congr_ae (ae_of_all _ fun z => by
        simp only [he,prod_inner_apply,v])
    _ = _ := by
      rw [charFun_prod,charFun_stdGaussian,charFun_stdGaussian,← Complex.exp_add]
      change Complex.exp (-((‖x‖ : ℂ)^2)/2 + -((‖y‖ : ℂ)^2)/2) = _
      push_cast
      congr 1
      ring

variable [CompleteSpace E] {G : Space b × Space h → Space m} {Y : Space b × Space h → E}
    (P : Space m → Space b × Space h) (Q : E → Space b × Space h)

theorem split_gaussian (hg : Measurable G) (hy : Measurable Y)
    (hG : ∀ z u, ⟪G z,u⟫ = ⟪z.1,(P u).1⟫ + ⟪z.2,(P u).2⟫)
    (hY : ∀ z v, ⟪Y z,v⟫ = ⟪z.1,(Q v).1⟫ + ⟪z.2,(Q v).2⟫)
    (hp : ∀ u, ‖(P u).1‖^2 + ‖(P u).2‖^2 = ‖u‖^2)
    (ho : ∀ u v, ⟪(P u).1,(Q v).1⟫ + ⟪(P u).2,(Q v).2⟫ = 0) :
    MeasurePreserving (fun z => (G z,Y z)) γ ((stdGaussian (Space m)).prod ((γ).map Y)) := by
  let f := fun z => (G z,Y z)
  have hf : Measurable f := hg.prodMk hy
  let : IsProbabilityMeasure ((γ).map f) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  let : IsProbabilityMeasure ((γ).map Y) :=
    (Measure.isProbabilityMeasure_map_iff hy.aemeasurable).mpr inferInstance
  refine ⟨hf,charFun_eq_prod_iff.mp ?_⟩
  intro t
  let u := t.ofLp.1
  let v := t.ofLp.2
  have ht : Measurable (toLp 2 : Space m × E → WithLp 2 (Space m × E)) :=
    (MeasurableEquiv.toLp 2 _).measurable
  have he (z) : ⟪(toLp 2 ∘ f) z,t⟫ =
      ⟪z.1,(P u).1+(Q v).1⟫ + ⟪z.2,(P u).2+(Q v).2⟫ := by
    simp only [Function.comp_apply,prod_inner_apply,f,hG,hY,inner_add_right,u,v]
    ring
  have hn : ‖(P u).1+(Q v).1‖^2 + ‖(P u).2+(Q v).2‖^2 =
      ‖u‖^2 + (‖(Q v).1‖^2 + ‖(Q v).2‖^2) := by
    rw [norm_add_sq_real,norm_add_sq_real]
    linarith only [hp u,ho u v]
  rw [Measure.map_map ht hf,pair_characteristic (ht.comp hf) t _ _ he,hn,
    charFun_stdGaussian,pair_characteristic hy v _ _ (fun z => hY z v),← Complex.exp_add]
  push_cast
  unfold u
  congr 1
  ring

end Six.OutputSecond
