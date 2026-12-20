import Six.NoisyShift
import Six.TransportPartner
import Six.Payment

/-! Replacing an interfering word while retaining side information.
The side observation can include the other coordinates of the output. -/

noncomputable section

namespace Six.NoisyConditional

open MeasureTheory ProbabilityTheory InformationTheory Letters.Channel
open GaussianInputs HeatShift
open scoped ENNReal ProbabilityTheory

variable {n : ℕ} {Ω U : Type} [MeasurableSpace Ω] [MeasurableSpace U]
    {a g q d A T : ℝ}

/-- The Gaussian partner has variance q on each axis. T is an upper
bound on ordinary conditional relative entropy in nats. -/
theorem partner (μ : Measure Ω) [IsProbabilityMeasure μ]
    {L : Ω → U} {Z : Ω → Space n} (hL : Measurable L) (hZ : Measurable Z)
    (hq : 0 < q) (hT : 0 ≤ T)
    (hc : klDiv (μ.map (fun x => (L x,Z x))) ((μ.map L).prod (normal n q)) ≤
      ENNReal.ofReal T) :
    ∃ P : Kernel Ω (Space n), IsMarkovKernel P ∧
      (μ ⊗ₘ P).map (fun w => (L w.1,w.2)) = (μ.map L).prod (normal n q) ∧
      Integrable (fun w => ‖Z w.1 - w.2‖^2) (μ ⊗ₘ P) ∧
      (∫ w, ‖Z w.1 - w.2‖^2 ∂μ ⊗ₘ P) ≤ 2*q*T := by
  let V : Space n ≃L[ℝ] Space n :=
    (LinearEquiv.smulOfUnit (M := Space n)
      (Units.mk0 (Real.sqrt q) (by positivity))).toContinuousLinearEquiv
  let : IsProbabilityMeasure ((stdGaussian (Space n)).map V) :=
    (Measure.isProbabilityMeasure_map_iff V.continuous.aemeasurable).mpr inferInstance
  obtain ⟨P,hP,hjoint,hcost⟩ :=
    (VectorTransport.covariance V).partner (by fun_prop) μ hL hZ
  refine ⟨P,hP,hjoint,?_⟩
  let c := fun w : Ω × Space n => ‖Z w.1 - w.2‖^2
  have hm : Measurable c := by unfold c; fun_prop
  have hn : 0 ≤ᵐ[μ ⊗ₘ P] c := ae_of_all _ fun _ => sq_nonneg _
  have he (w : Ω × Space n) : ENNReal.ofReal (c w) =
      ENNReal.ofReal q * ENNReal.ofReal (‖V.symm (Z w.1 - w.2)‖^2) := by
    have hh : Real.sqrt q • V.symm (Z w.1-w.2) = Z w.1-w.2 := V.apply_symm_apply _
    have hd := congrArg (fun y => ‖y‖^2) hh
    simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, Real.sq_sqrt hq.le] at hd
    rw [← ENNReal.ofReal_mul hq.le, hd]
  have hb : (∫⁻ w, ENNReal.ofReal (c w) ∂μ ⊗ₘ P) ≤ ENNReal.ofReal (2*q*T) := by
    simp_rw [he]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (mul_le_mul_right (hcost.trans (mul_le_mul_right hc 2)) _).trans_eq ?_
    rw [← mul_assoc, mul_comm (ENNReal.ofReal q), ENNReal.ofReal_mul (by positivity : 0 ≤ 2*q),
      ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2), ENNReal.ofReal_ofNat]
  have hi : Integrable c (μ ⊗ₘ P) := ⟨hm.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal hn).mpr (lt_of_le_of_lt hb ENNReal.ofReal_lt_top)⟩
  refine ⟨hi,?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn,
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at hb
  exact hb


private theorem add_normal (n : ℕ) {p : ℝ} (hp : 0 ≤ p) (hd : 0 ≤ d) :
    MeasurePreserving (fun z : Space n × Space n => z.1 + z.2)
      ((normal n p).prod (normal n d)) (normal n (p+d)) := by
  have he : GaussianInputs.mix (n := n) 1 = fun z => z.1 + z.2 := by
    funext z
    simp [GaussianInputs.mix]
  simpa only [he, one_pow, one_mul] using (mix_law (n := n) 1 hp hd)

private theorem add_after_partner (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : Ω → Space n} {V : Ω → U} (hX : Measurable X) (hV : Measurable V)
    (P : Kernel Ω (Space n)) [IsMarkovKernel P] (ha : a^2 = g)
    (hq : 0 < q) (hd : 0 < d)
    (hj : (μ ⊗ₘ P).map (fun w => ((X w.1,V w.1),w.2)) =
      (μ.map (fun x => (X x,V x))).prod (normal n q)) :
    observation (μ ⊗ₘ P) (fun w => X w.1 + a • w.2) (fun w => V w.1) (normal n d) =
      observation μ X V (normal n (g*q+d)) := by
  let L : Ω → Space n × U := fun w => (X w,V w)
  have hL : Measurable L := hX.prodMk hV
  let ν := μ.map L
  let : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hL.aemeasurable).mpr
    inferInstance
  have hp : MeasurePreserving (fun w : Ω × Space n => (L w.1,w.2))
      (μ ⊗ₘ P) (ν.prod (normal n q)) := ⟨(hL.comp measurable_fst).prodMk measurable_snd,hj⟩
  have ha' := scale (n := n) a hq.le
  rw [ha] at ha'
  have hz := (add_normal n (mul_nonneg (ha ▸ sq_nonneg a) hq.le) hd.le).comp
    (ha'.prod (MeasurePreserving.id (normal n d)))
  have ht := ((MeasurePreserving.id ν).prod hz).comp
    ((measurePreserving_prodAssoc ν (normal n q) (normal n d)).comp
      (hp.prod (MeasurePreserving.id (normal n d))))
  let f := fun z : (Space n × U) × Space n => (z.1.1 + z.2,z.1.2)
  have hf : Measurable f := by unfold f; fun_prop
  have h₀ : MeasurePreserving L μ ν := ⟨hL,rfl⟩
  have h₁ := h₀.prod (MeasurePreserving.id (normal n (g*q+d)))
  have he := (congrArg (Measure.map f) ht.map_eq).trans
    (congrArg (Measure.map f) h₁.map_eq).symm
  rw [Measure.map_map hf ht.measurable, Measure.map_map hf h₁.measurable] at he
  unfold HeatShift.observation
  refine Eq.trans ?_ he
  refine congrArg (Measure.map · _) (funext fun z => ?_)
  exact Prod.ext (add_assoc _ _ _) rfl


/-- Conditional version of Gaussian replacement. V is the part of the
observation that is kept. The change of interference is charged relative
to the joint reference for Z given the signal and that observation. -/
theorem conditional (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X Z : Ω → Space n} {V : Ω → U} (hX : Measurable X) (hV : Measurable V)
    (hZ : Measurable Z) (ha : a^2 = g) (hq : 0 < q) (hd : 0 < d)
    (hA : 0 ≤ A) (hT : 0 ≤ T)
    (hc : klDiv (μ.map (fun x => ((X x,V x),Z x)))
      ((μ.map (fun x => (X x,V x))).prod (normal n q)) ≤ ENNReal.ofReal T) :
    klDiv (observation μ X V (normal n (g*q+d)))
        ((normal n (A+d)).prod (μ.map V)) ≤
      klDiv (μ.map (fun x => (X x+a • Z x,V x))) ((normal n A).prod (μ.map V)) +
        ENNReal.ofReal (g*q*T/d) := by
  obtain ⟨P,hP,hjoint,hi,he⟩ := partner μ (hX.prodMk hV) hZ hq hT hc
  let Y := fun w : Ω × Space n => X w.1 + a • Z w.1
  let Y' := fun w : Ω × Space n => X w.1 + a • w.2
  have hm : Measurable Y := (hX.comp measurable_fst).add ((hZ.comp measurable_fst).const_smul a)
  have hm' : Measurable Y' := (hX.comp measurable_fst).add (measurable_snd.const_smul a)
  have hh : (fun w => ‖Y' w - Y w‖^2) = fun w => g * ‖Z w.1 - w.2‖^2 := by
    funext w
    dsimp [Y,Y']
    rw [add_sub_add_left_eq_sub, ← smul_sub, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      ha, norm_sub_rev w.2]
  have hI : Integrable (fun w => ‖Y' w - Y w‖^2) (μ ⊗ₘ P) := by
    rw [hh]
    exact hi.const_mul _
  have h := conditional_shift (μ ⊗ₘ P) (normal n A) hm hm' (hV.comp measurable_fst) hd hI
  dsimp only at h
  have horig : (μ ⊗ₘ P).map (fun w => (Y w,(V ∘ Prod.fst) w)) =
      μ.map (fun w => (X w+a • Z w,V w)) := by
    have hr : Measurable (fun w => (X w + a • Z w,V w)) := (hX.add (hZ.const_smul a)).prodMk hV
    have hc' : (μ ⊗ₘ P).map Prod.fst = μ := Measure.fst_compProd μ P
    have htmp := congrArg (Measure.map (fun w => (X w + a • Z w,V w))) hc'
    rw [Measure.map_map hr measurable_fst] at htmp
    exact htmp
  have hv : (μ ⊗ₘ P).map (V ∘ Prod.fst) = μ.map V := by
    rw [← Measure.map_map hV measurable_fst, ← Measure.fst, Measure.fst_compProd]
  have hid : observation (μ ⊗ₘ P) Y' (V ∘ Prod.fst) (normal n d) =
      observation μ X V (normal n (g*q+d)) := add_after_partner μ hX hV P ha hq hd hjoint
  rw [horig, hv, (add_normal n hA hd.le).map_eq, hid, hh, integral_const_mul] at h
  apply h.trans
  refine add_le_add le_rfl (ENNReal.ofReal_le_ofReal ?_)
  refine (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left he (ha ▸ sq_nonneg a)) (by positivity : 0 ≤ 2*d)).trans_eq ?_
  ring


variable {Ξ V : Type} [MeasurableSpace Ξ] [MeasurableSpace V]

/-- A side observation made from the old observation and an independent
experiment cannot increase the conditional divergence of the noise. -/
theorem append_independent (μ : Measure Ω) (ν : Measure Ξ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {W : Ω → U} {Z : Ω → Space n} {F : U × Ξ → V}
    (hW : Measurable W) (hZ : Measurable Z) (hF : Measurable F) (q : ℝ) :
    klDiv ((μ.prod ν).map (fun p => (F (W p.1,p.2),Z p.1)))
      (((μ.prod ν).map (fun p => F (W p.1,p.2))).prod (normal n q)) ≤
    klDiv (μ.map (fun x => (W x,Z x))) ((μ.map W).prod (normal n q)) := by
  let G := normal n q
  let P := μ.map (fun x => (W x,Z x))
  let M := μ.map W
  let Q := M.prod G
  let : IsProbabilityMeasure P :=
    (Measure.isProbabilityMeasure_map_iff (hW.prodMk hZ).aemeasurable).mpr inferInstance
  let : IsProbabilityMeasure M :=
    (Measure.isProbabilityMeasure_map_iff hW.aemeasurable).mpr inferInstance
  let : IsProbabilityMeasure G := normal_prob
  let : IsProbabilityMeasure Q := by unfold Q; infer_instance
  let f := fun z : (U × Space n) × Ξ => (F (z.1.1,z.2),z.1.2)
  have hf : Measurable f :=
    (hF.comp (measurable_fst.fst.prodMk measurable_snd)).prodMk measurable_fst.snd
  have hp : MeasurePreserving (fun x => (W x,Z x)) μ P := ⟨hW.prodMk hZ,rfl⟩
  have hactual : (P.prod ν).map f =
      (μ.prod ν).map (fun p => (F (W p.1,p.2),Z p.1)) := by
    have hh := hp.prod (MeasurePreserving.id ν)
    rw [← hh.map_eq, Measure.map_map hf hh.measurable]
    rfl
  have hswap : MeasurePreserving (fun z : (U × Space n) × Ξ => ((z.1.1,z.2),z.1.2))
      (Q.prod ν) ((M.prod ν).prod G) :=
    ((measurePreserving_prodAssoc M ν G).symm MeasurableEquiv.prodAssoc).comp
      (((MeasurePreserving.id M).prod Measure.measurePreserving_swap).comp
        (measurePreserving_prodAssoc M G ν))
  have hside : (M.prod ν).map F = (μ.prod ν).map (fun p => F (W p.1,p.2)) := by
    have hw : MeasurePreserving W μ M := ⟨hW,rfl⟩
    have hh := hw.prod (MeasurePreserving.id ν)
    rw [← hh.map_eq, Measure.map_map hF hh.measurable]
    rfl
  have href : (Q.prod ν).map f =
      ((μ.prod ν).map (fun p => F (W p.1,p.2))).prod G := by
    have he := Measure.map_prod_map (M.prod ν) G hF measurable_id
    rw [Measure.map_id,hside,← hswap.map_eq,Measure.map_map
      (hF.prodMap measurable_id) hswap.measurable] at he
    exact he.symm
  have hk : klDiv (P.prod ν) (Q.prod ν) = klDiv P Q := by
    simpa only [Measure.compProd_const] using
      klDiv_compProd_left P Q (Kernel.const (U × Space n) ν)
  have he := (klDiv_map_le (P.prod ν) (Q.prod ν) hf).trans_eq hk
  rw [hactual,href] at he
  exact he


/-- The low coordinates are replaced while all the high readings
are kept. The first experiment supplies the clean interference Z and
the other readings W of the interfering word. The second experiment
supplies the input X. The receiver can use any side observation made
from W and the second experiment. Ordinary KL is used on both sides. -/
theorem remove_low (μ : Measure Ω) (ν : Measure Ξ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {W : Ω → U} {Z : Ω → Space n} {X : Ξ → Space n} {F : U × Ξ → V}
    (hW : Measurable W) (hZ : Measurable Z) (hX : Measurable X) (hF : Measurable F)
    {p θ : ℝ} (ha : a^2 = g) (hq : 0 < q) (hp : 0 ≤ p) (hθ : g*q < θ)
    (hT : 0 ≤ T)
    (hc : klDiv (μ.map (fun x => (W x,Z x))) ((μ.map W).prod (normal n q)) ≤
      ENNReal.ofReal T) :
    let M := μ.prod ν
    let B := fun w : Ω × Ξ => F (W w.1,w.2)
    klDiv (observation M (X ∘ Prod.snd) B (normal n θ))
        ((normal n (p+θ)).prod (M.map B)) ≤
      klDiv (M.map (fun w => (X w.2 + a • Z w.1,B w)))
        ((normal n (p+g*q)).prod (M.map B)) + ENNReal.ofReal (g*q*T/(θ-g*q)) := by
  let L : U × Ξ → Space n × V := fun w => (X w.2,F w)
  have hL : Measurable L := (hX.comp measurable_snd).prodMk hF
  have hc' := (append_independent μ ν hW hZ hL q).trans hc
  have hg : 0 ≤ g := ha ▸ sq_nonneg a
  have he := conditional (μ.prod ν) (hX.comp measurable_snd)
    (hF.comp ((hW.comp measurable_fst).prodMk measurable_snd)) (hZ.comp measurable_fst)
    ha hq (sub_pos.mpr hθ) (show 0 ≤ p+g*q by positivity) hT hc'
  rw [add_sub_cancel, add_assoc p, add_sub_cancel] at he
  exact he


/-- The extra information used to disclose Z to the receiver is at
most the conditional divergence in the Gaussian replacement bound. -/
theorem first_disclosure (μ : Measure Ω) (ν : Measure Ξ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [StandardBorelSpace V] [Nonempty V]
    {W : Ω → U} {Z : Ω → Space n} {F : U × Ξ → V}
    (hW : Measurable W) (hZ : Measurable Z) (hF : Measurable F) (q : ℝ) :
    let M := (μ.prod ν).map (fun p => (Z p.1,F (W p.1,p.2)))
    klDiv M (M.fst.prod M.snd) ≤
      klDiv (μ.map (fun x => (W x,Z x))) ((μ.map W).prod (normal n q)) := by
  let f := fun p : Ω × Ξ => F (W p.1,p.2)
  have hf : Measurable f := hF.comp ((hW.comp measurable_fst).prodMk measurable_snd)
  let M := (μ.prod ν).map (fun p => (Z p.1,f p))
  have hz : Measurable (fun p : Ω × Ξ => Z p.1) := hZ.comp measurable_fst
  let : IsProbabilityMeasure M :=
    (Measure.isProbabilityMeasure_map_iff (hz.prodMk hf).aemeasurable).mpr inferInstance
  have he : M.snd = (μ.prod ν).map f := Measure.snd_map_prodMk hz hf
  have h := information_le M (normal n q)
  conv_rhs at h => rw [he]
  refine h.trans ?_
  have h' := append_independent μ ν hW hZ hF q
  refine le_trans ?_ h'
  have hs := klDiv_map_le ((μ.prod ν).map (fun p => (f p,Z p.1)))
    (((μ.prod ν).map f).prod (normal n q)) measurable_swap
  rw [Measure.prod_swap, Measure.map_map measurable_swap (hf.prodMk hz)] at hs
  exact hs

/-- Separate the marginal divergence of the pilot from the information
it gives about the other receiver coordinates. This is the form needed
when the entropy of those coordinates is conditioned on the pilot. -/
theorem remove_low_chain (μ : Measure Ω) (ν : Measure Ξ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [StandardBorelSpace V] [Nonempty V]
    {W : Ω → U} {Z : Ω → Space n} {X : Ξ → Space n} {F : U × Ξ → V}
    (hW : Measurable W) (hZ : Measurable Z) (hX : Measurable X) (hF : Measurable F)
    {p θ : ℝ} (ha : a^2 = g) (hq : 0 < q) (hp : 0 ≤ p) (hθ : g*q < θ)
    (hT : 0 ≤ T)
    (hc : klDiv (μ.map (fun x => (W x,Z x))) ((μ.map W).prod (normal n q)) ≤
      ENNReal.ofReal T) :
    let M := μ.prod ν
    let B := fun w : Ω × Ξ => F (W w.1,w.2)
    let K := observation M (X ∘ Prod.snd) B (normal n θ)
    klDiv K.fst (normal n (p+θ)) + klDiv K (K.fst.prod K.snd) ≤
      klDiv (M.map (fun w => (X w.2 + a • Z w.1,B w)))
        ((normal n (p+g*q)).prod (M.map B)) + ENNReal.ofReal (g*q*T/(θ-g*q)) := by
  intro M B K
  have hb : Measurable B := hF.comp ((hW.comp measurable_fst).prodMk measurable_snd)
  have hx : Measurable (X ∘ (@Prod.snd Ω Ξ)) := hX.comp measurable_snd
  let : IsProbabilityMeasure M := by unfold M; infer_instance
  let : IsProbabilityMeasure K := (Measure.isProbabilityMeasure_map_iff
    (((hx.comp measurable_fst).add measurable_snd).prodMk
      (hb.comp measurable_fst)).aemeasurable).mpr inferInstance
  rw [← show Letters.ListIndex.info K K.snd = klDiv K (K.fst.prod K.snd) from rfl,
    ← Letters.ListIndex.chain, show K.snd = M.map B from observation_snd M hx hb (normal n θ)]
  exact remove_low μ ν hW hZ hX hF ha hq hp hθ hT hc

/-- The three costs involving the clean low observation are the
replacement, the disclosure and the marginal clean divergence.
After weighting they fit into the loss R with a factor of order √g. -/
theorem weighted_cost {p α θ τ h R : ℝ} (hg : 0 < g) (hg' : g ≤ 1) (hp : 0 < p)
    (hα : 1/4 ≤ α) (hstationary : α*g*((1+g)*p+g)*(1+p) = 1)
    (hθ : 6*Real.sqrt g ≤ θ) (hτ : τ < 1) (hh : h ≤ 3) (hh' : 0 ≤ h)
    (hT : 0 ≤ T) (hR : 0 ≤ R) (hscore : T ≤ (1+p)*R/(1-τ)) :
    0 < θ-g*(1+p) ∧
    g*h*(g*(1+p)*T/(θ-g*(1+p)) + T + T) ≤ 27*Real.sqrt g*R/(1-τ) := by
  have hc := (Payment.low_coefficients (lam := 0) (ε := 0) hg hg' hp hα
    (by norm_num) (by linarith) hstationary).1
  have hd : 0 < θ-g*(1+p) := by linarith only [hc,hθ,Real.sqrt_pos.mpr hg]
  have hi : g*(1+p)*T/(θ-g*(1+p)) ≤ T := by
    rw [div_le_iff₀ hd,mul_comm T]
    exact mul_le_mul_of_nonneg_right (by linarith only [hc,hθ]) hT
  refine ⟨hd,?_⟩
  calc
    _ ≤ g*h*(3*T) := mul_le_mul_of_nonneg_left (by linarith only [hi]) (by positivity)
    _ ≤ g*3*(3*((1+p)*R/(1-τ))) := by gcongr
    _ = 9*(g*(1+p))*R/(1-τ) := by ring
    _ ≤ _ := by
      have hh₁ := mul_le_mul_of_nonneg_right hc hR
      exact div_le_div_of_nonneg_right (by linarith only [hh₁]) (sub_nonneg.mpr hτ.le)

end Six.NoisyConditional

