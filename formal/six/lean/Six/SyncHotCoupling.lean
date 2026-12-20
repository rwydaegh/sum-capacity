import Six.SyncHotLaw

/-! Pair the joint reading with a reading of the first word alone.
The same message of the first word occurs in both readings. -/

noncomputable section
namespace Six.SyncHot
open MeasureTheory ProbabilityTheory InformationTheory Letters Letters.Channel
  Letters.Entropy HeatBlocks Real SyncJoin GaussianInputs

variable {n m : ℕ}

theorem square (x : Space (n+m)) (b : Space n) (w r t : Space m) (u : ℝ) :
    ‖(x + stack 0 (u • t)) - (x + stack b (u • w) + stack 0 (u • r))‖^2 =
      ‖b‖^2 + u^2 * ‖w+r-t‖^2 := by
  have he : stack b (u • w) + stack 0 (u • r) - stack 0 (u • t) =
      stack b (u • (w+r-t)) := by
    rw [sub_eq_iff_eq_add,← stack_add,← stack_add,add_zero,← smul_add,← smul_add,
      sub_add_cancel]
  rw [norm_sub_rev,add_assoc,add_sub_add_left_eq_sub,he,stack_sq,norm_smul,
    Real.norm_eq_abs,mul_pow,sq_abs]

variable (X Z : Word (n+m)) (B : Z.I → Space n) (u : ℝ)

local notation "Ω₁" => (X.I × ((Z.I × Space m) × Space m))
local notation "V" => highProfile n m u
local notation "A" => axes (n+m)

def both (z : X.I × Z.I) :=
  X.X z.1 + stack (B z.2) (u • sndMap n m (Z.X z.2))

def before (z : Ω₁) := both X Z B u (z.1,z.2.1.1) + stack (0 : Space n) (u • z.2.1.2)

def after (z : Ω₁) := X.X z.1 + stack (0 : Space n) (u • z.2.2)

variable {ρ : Measure (((Z.I × Space m) × Space m))} [IsProbabilityMeasure ρ]

set_option maxHeartbeats 550000 in
theorem before_law (hp : MeasurePreserving Prod.fst ρ (Z.p.dist.prod (normal m 1.6))) :
    MeasurePreserving (before X Z B u) (X.p.dist.prod ρ)
      (((ShiftLaw.mix X.p Z.p).dist.map (both X Z B u)) ∗ gaussian A (fun i => 1.6*V i)) := by
  rw [← prod_mix]
  have hm : MeasurePreserving (fun z : Ω₁ => ((z.1,z.2.1.1),z.2.1.2)) (X.p.dist.prod ρ)
      ((X.p.dist.prod Z.p.dist).prod (normal m 1.6)) :=
    ((measurePreserving_prodAssoc X.p.dist Z.p.dist (normal m 1.6)).symm
    MeasurableEquiv.prodAssoc).comp ((MeasurePreserving.id X.p.dist).prod hp)
  have he : MeasurePreserving (both X Z B u) (X.p.dist.prod Z.p.dist)
      ((X.p.dist.prod Z.p.dist).map (both X Z B u)) := ⟨measurable_of_finite _,rfl⟩
  have ha := plus_law he (high_normal n m u (v := 1.6) (by norm_num))
  have hb := ha.comp hm
  unfold before
  exact hb

theorem after_law (hp : MeasurePreserving Prod.snd ρ (normal m 2.6)) :
    MeasurePreserving (after X Z u) (X.p.dist.prod ρ)
      ((X.p.dist.map X.X) ∗ gaussian A (fun i => 2.6*V i)) := by
  have he : MeasurePreserving X.X X.p.dist (X.p.dist.map X.X) := ⟨measurable_of_finite _,rfl⟩
  exact plus_law he ((high_normal n m u (v := 2.6) (by norm_num)).comp hp)

def expense (z : ((Z.I × Space m) × Space m)) := ‖sndMap n m (Z.X z.1.1) + z.1.2 - z.2‖^2

theorem cost (hp : MeasurePreserving Prod.fst ρ (Z.p.dist.prod (normal m 1.6)))
    (hi : Integrable (expense Z) ρ)
    (hc : (∫ z, expense Z z ∂ρ) ≤ 2.6*Setup.highLoss n m Z) :
    Integrable (fun z => ‖after X Z u z - before X Z B u z‖^2) (X.p.dist.prod ρ) ∧
      (∫ z, ‖after X Z u z - before X Z B u z‖^2 ∂X.p.dist.prod ρ) ≤
          (∫ a, ‖B a‖^2 ∂Z.p.dist) + 2.6*u^2*Setup.highLoss n m Z := by
  let f := fun a => ‖B a‖^2
  have he : MeasurePreserving (fun z => z.1.1) ρ Z.p.dist :=
    (measurePreserving_fst (μ := Z.p.dist) (ν := normal m 1.6)).comp hp
  have hf : Integrable f Z.p.dist := Integrable.of_finite
  have hj : Integrable (fun z => f z.1.1) ρ := he.hasLaw.integrable_comp hf
  have hd : (fun z => ‖after X Z u z - before X Z B u z‖^2) =
      fun z : Ω₁ => f z.2.1.1 + u^2 * expense Z z.2 :=
    funext fun _ => square _ _ _ _ _ _
  rw [hd]
  refine ⟨(hj.add (hi.const_mul (u^2))).comp_snd X.p.dist,?_⟩
  rw [integral_fun_snd (fun z => f z.1.1 + u^2 * expense Z z),probReal_univ,one_smul,
    integral_add hj (hi.const_mul _),integral_const_mul]
  have hs : (∫ z, f z.1.1 ∂ρ) = ∫ a, ‖B a‖^2 ∂Z.p.dist :=
    he.hasLaw.integral_comp (f := f) hf.aestronglyMeasurable
  exact add_le_add hs.le ((mul_le_mul_of_nonneg_left hc (sq_nonneg u)).trans_eq (by ring))

end Six.SyncHot
