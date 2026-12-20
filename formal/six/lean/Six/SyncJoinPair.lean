import Six.SyncDecouple

/-! Concatenation of the two sets of coordinates in the synchronized
reading. The low coordinates are first, in their original order. -/

noncomputable section
namespace Six.SyncJoin

open MeasureTheory ProbabilityTheory Letters.Channel HeatBlocks Real WithLp

variable {n m : ℕ}

def unstack (n m : ℕ) : Space (n+m) ≃L[ℝ] Space n × Space m :=
  EuclideanSpace.finAddEquivProd

def pack (n m : ℕ) : Space n × Space m ≃ᵐ Space (n+m) :=
  (unstack n m).symm.toHomeomorph.toMeasurableEquiv

def stack (x : Space n) (y : Space m) := pack n m (x,y)

theorem stack_left (x : Space n) (y : Space m) (i : Fin n) :
    stack x y (Fin.castAdd m i) = x i :=
  congrArg (fun z : Space n × Space m => z.1 i) ((unstack n m).apply_symm_apply (x,y))

theorem stack_right (x : Space n) (y : Space m) (i : Fin m) :
    stack x y (Fin.natAdd n i) = y i :=
  congrArg (fun z : Space n × Space m => z.2 i) ((unstack n m).apply_symm_apply (x,y))

theorem stack_ext {x y : Space (n+m)}
    (hl : ∀ i : Fin n, x (Fin.castAdd m i) = y (Fin.castAdd m i))
    (hr : ∀ i : Fin m, x (Fin.natAdd n i) = y (Fin.natAdd n i)) : x = y := by
  apply (unstack n m).injective
  exact Prod.ext (PiLp.ext hl) (PiLp.ext hr)

theorem stack_add (x u : Space n) (y v : Space m) :
    stack (x+u) (y+v) = stack x y + stack u v :=
  map_add (unstack n m).symm (x,y) (u,v)

theorem stack_sq (x : Space n) (y : Space m) : ‖stack x y‖^2 = ‖x‖^2 + ‖y‖^2 := by
  simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_add, stack_left, stack_right]

theorem pack_std (n m : ℕ) :
    ((stdGaussian (Space n)).prod (stdGaussian (Space m))).map (pack n m) =
      stdGaussian (Space (n+m)) := by
  let W := WithLp 2 (Space n × Space m)
  let e : W ≃ₗᵢ[ℝ] Space (n+m) :=
    { toLinearEquiv := (WithLp.linearEquiv 2 ℝ _).trans (unstack n m).symm.toLinearEquiv
      norm_map' := by
        intro z
        apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
        rw [prod_norm_sq_eq_of_L2]
        exact stack_sq z.ofLp.1 z.ofLp.2 }
  have h : ((stdGaussian (Space n)).prod (stdGaussian (Space m))).map (toLp 2) =
      stdGaussian W := by
    apply Measure.ext_of_charFun
    funext t
    rw [charFun_prod, charFun_stdGaussian, charFun_stdGaussian, charFun_stdGaussian,
      ← Complex.exp_add]
    have ht := congrArg (fun z : ℝ => (z : ℂ)) (prod_norm_sq_eq_of_L2 t)
    push_cast at ht
    change (‖t‖ : ℂ)^2 = (‖t.ofLp.1‖ : ℂ)^2 + (‖t.ofLp.2‖ : ℂ)^2 at ht
    congr 1
    linear_combination ht / 2
  have hm : Measurable (toLp 2 : Space n × Space m → W) :=
    (MeasurableEquiv.toLp 2 _).measurable
  rw [← stdGaussian_map e, ← h, Measure.map_map e.continuous.measurable hm]
  rfl

def cat {α : Type} (x : Fin n → α) (y : Fin m → α) : Fin (n+m) → α :=
  Fin.append x y

@[simp] theorem cat_left {α : Type} (x : Fin n → α) (y : Fin m → α) (i : Fin n) :
    cat x y (Fin.castAdd m i) = x i := Fin.append_left _ _ _

@[simp] theorem cat_right {α : Type} (x : Fin n → α) (y : Fin m → α) (i : Fin m) :
    cat x y (Fin.natAdd n i) = y i := Fin.append_right _ _ _

abbrev axes (n : ℕ) := EuclideanSpace.basisFun (Fin n) ℝ

theorem root_apply (B : Fin n → ℝ) (x : Space n) (i : Fin n) :
    rootMap (axes n) B x i = √(B i) * x i := by
  simpa only [rootMap, axes, EuclideanSpace.basisFun_inner] using
    FineRotation.diag_inner (axes n) (fun j => √(B j)) i x

theorem stack_root (B : Fin n → ℝ) (C : Fin m → ℝ) (x : Space n) (y : Space m) :
    stack (rootMap (axes n) B x) (rootMap (axes m) C y) =
      rootMap (axes (n+m)) (cat B C) (stack x y) := by
  apply stack_ext <;> intro i <;> simp only [root_apply, stack_left, stack_right, cat_left, cat_right]

theorem pack_gaussian (B : Fin n → ℝ) (C : Fin m → ℝ) :
    ((gaussian (axes n) B).prod (gaussian (axes m) C)).map (pack n m) =
      gaussian (axes (n+m)) (cat B C) := by
  have hb := (rootMap (axes n) B).continuous.measurable
  have hc := (rootMap (axes m) C).continuous.measurable
  rw [gaussian, gaussian, gaussian, Measure.map_prod_map _ _ hb hc,
    Measure.map_map (pack n m).measurable (hb.prodMap hc), ← pack_std n m,
    Measure.map_map (rootMap _ _).continuous.measurable (pack n m).measurable]
  exact congrArg (Measure.map · _) (funext fun z => stack_root B C z.1 z.2)

end Six.SyncJoin
