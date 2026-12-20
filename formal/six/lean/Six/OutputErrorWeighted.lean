import Six.OutputErrorRaw
import Six.OutputErrorTurn

/-! # Projection of the relative pilot score under heating

Scaling by the reference variance makes the later relative score the
projection of the earlier one. The auxiliary innovation is orthogonal
to the whole heated reading, including its side observation.
-/

noncomputable section
namespace Six.OutputError

open Letters MeasureTheory ProbabilityTheory Real
open scoped ENNReal ProbabilityTheory RealInnerProductSpace

variable {E Ω B ι : Type} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace Ω] [MeasurableSpace B] (e : OrthonormalBasis ι ℝ E)
    (ν : Measure B) [IsProbabilityMeasure ν] (K : Kernel B Ω) [IsMarkovKernel K]
    {X : Ω → E} {s t : ℝ} (p : ℝ) (hX : Measurable X) (hi : MemLp X 2 (K ∘ₘ ν))

local notation "P" => experiment ν K E
local notation "D" => B × Ω × E
local notation "γ" => stdGaussian E
local notation "M₀" => Measure.prod P γ

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Ω]
  [MeasurableSpace B] in
theorem proxy_change (hs : 0 < s) (hst : s < t) (z : D × E) :
    proxy X p s z.1 - proxy X p t (warm s t z) =
      (p * √(t-s) / (√s*√t)) • (rotateFresh s t z).2 := by
  have ht := hs.trans hst
  have hr := sqrt_pos.mpr hs
  have hu := sqrt_pos.mpr ht
  have hv : p*inverseDev s - (p*inverseDev t)*(√s/√t) =
      p*√(t-s)/(√s*√t)*(√(t-s)/√t) := by
    unfold inverseDev
    field_simp
    rw [sq_sqrt hs.le,sq_sqrt ht.le,sq_sqrt (sub_pos.mpr hst).le]
  have hw : (p*inverseDev t)*(√(t-s)/√t) =
      (p*√(t-s)/(√s*√t))*(√s/√t) := by unfold inverseDev; field_simp
  have hm : (warm s t z).2.1 = z.1.2.1 := rfl
  have hn : (rotateFresh s t z).2 =
      (√(t-s)/√t) • z.1.2.2 - (√s/√t) • z.2 := by
    simp only [rotateFresh,noises,add_sub_cancel]
  rw [proxy,proxy,hm,sub_sub_sub_cancel_right,warm_eq,hn,smul_add,smul_sub,
    smul_smul,smul_smul,smul_smul,smul_smul,← hv,← hw,sub_smul]
  abel

theorem raw_tests (hX : Measurable X) (hi : MemLp X 2 (K ∘ₘ ν)) (ht : 0 < t) :
    Tests P (view (fun x => inverseDev t • X x)) (raw K X p t) (proxy X p t) :=
  proxy_test (conditional_tests ν K (X := fun x => inverseDev t • X x) (hX.const_smul _))
    (mixed_lp ν K _ (hX.const_smul _)) (noise_lp ν K) (latent_lp ν K hi) p ht

omit [MeasurableSpace Ω] in
theorem later_read (hs : 0 < s) (hst : s < t) :
    let V := view (B := B) (fun x => inverseDev s • X x)
    let T := view (B := B) (fun x => inverseDev t • X x)
    ∃ G : (B × E) × E → B × E, Measurable G ∧
      T ∘ warm s t = fun z => G (V z.1,z.2) := by
  let G (z : (B × E) × E) := (z.1.1,(√s/√t) • z.1.2 + (√(t-s)/√t) • z.2)
  have he : √s/√t * inverseDev s = inverseDev t := by
    have := sqrt_pos.mpr hs
    have := sqrt_pos.mpr (hs.trans hst)
    unfold inverseDev
    field_simp
  refine ⟨G,by unfold G; fun_prop,?_⟩
  funext z
  simp only [Function.comp_apply,view,G,smul_add,smul_smul,he,add_assoc,warm_eq]
  rfl

set_option maxHeartbeats 600000 in
include e in
theorem relative_pair (hs : 0 < s) (hst : s < t)
    (hX : Measurable X) (hi : MemLp X 2 (K ∘ₘ ν)) :
    (∫ z, ⟪raw K X p s z.1,raw K X p t (warm s t z)⟫ ∂M₀) =
      ∫ z, ‖raw K X p t z‖^2 ∂P := by
  have ht := hs.trans hst
  have hw := warm_law e ν K hs hst
  have hz := raw_lp ν K hX hi p t
  have h₁ := raw_tests ν K p hX hi hs
  have h₂ := raw_tests ν K p hX hi ht
  have hh := h₁.product (ν := γ) (view_meas _ (hX.const_smul _))
    (raw_lp ν K hX hi p s) (proxy_lp ν K hi p s)
  obtain ⟨G,hG,he⟩ := later_read (B := B) (X := X) hs hst
  have hnew : Tests M₀ (view (fun x => inverseDev t • X x) ∘ warm s t)
      (fun z => raw K X p s z.1) (fun z => proxy X p s z.1) := by
    rw [he]
    exact hh.forget hG
  have h₃ : MemLp (fun z => raw K X p t (warm s t z)) 2 M₀ := hz.comp_measurePreserving hw
  have hp := hnew (displayed K X p t) (displayed_meas K hX p t) h₃
  have hq := (h₂.pull (view_meas _ (hX.const_smul _)) hz (proxy_lp ν K hi p t) hw)
    (displayed K X p t) (displayed_meas K hX p t) h₃
  have ha : MemLp (fun z => proxy X p s z.1) 2 M₀ := (proxy_lp ν K hi p s).comp_fst γ
  have hb : MemLp (fun z => proxy X p t (warm s t z)) 2 M₀ :=
    (proxy_lp ν K hi p t).comp_measurePreserving hw
  have hc : (∫ z, ⟪proxy X p s z.1,raw K X p t (warm s t z)⟫ ∂M₀) =
      ∫ z, ⟪proxy X p t (warm s t z),raw K X p t (warm s t z)⟫ ∂M₀ := by
    rw [← sub_eq_zero,← integral_sub (Heat.pair_int ha h₃) (Heat.pair_int hb h₃)]
    simp only [← inner_sub_left,proxy_change p hs hst,real_inner_smul_left,integral_const_mul,
      innovation_pair e ν K hs hst hz,mul_zero]
  refine hp.trans (hc.trans (hq.symm.trans ?_))
  simp only [Function.comp_apply,real_inner_self_eq_norm_sq,raw]
  exact hw.hasLaw.integral_comp hz.norm.integrable_sq.aestronglyMeasurable

include e in
theorem relative_energy (hs : 0 < s) (hst : s < t)
    (hX : Measurable X) (hi : MemLp X 2 (K ∘ₘ ν)) :
    (∫ z, ‖raw K X p t z‖^2 ∂P) ≤ ∫ z, ‖raw K X p s z‖^2 ∂P := by
  have hw := warm_law e ν K hs hst
  have hm := raw_lp ν K hX hi p t
  have hn := raw_lp ν K hX hi p s
  have h₁ : MemLp (fun z : D × E => raw K X p s z.1) 2 M₀ := hn.comp_fst γ
  have h₂ : MemLp (fun z => raw K X p t (warm s t z)) 2 M₀ := hm.comp_measurePreserving hw
  have he : 0 ≤ ∫ z, ‖raw K X p s z.1 - raw K X p t (warm s t z)‖^2 ∂M₀ :=
    integral_nonneg (fun _ => sq_nonneg _)
  have hc := (Heat.pair_int h₁ h₂).const_mul 2
  simp only [norm_sub_sq_real] at he
  rw [integral_add (h₁.norm.integrable_sq.sub' hc) h₂.norm.integrable_sq,
    integral_sub h₁.norm.integrable_sq hc,integral_const_mul,
    relative_pair e ν K p hs hst hX hi] at he
  have hu : (∫ z, ‖raw K X p s z.1‖^2 ∂M₀) = ∫ z, ‖raw K X p s z‖^2 ∂P :=
    measurePreserving_fst.hasLaw.integral_comp hn.norm.integrable_sq.aestronglyMeasurable
  have hv : (∫ z, ‖raw K X p t (warm s t z)‖^2 ∂M₀) = ∫ z, ‖raw K X p t z‖^2 ∂P :=
    hw.hasLaw.integral_comp hm.norm.integrable_sq.aestronglyMeasurable
  linarith only [he,hu,hv]

end Six.OutputError
