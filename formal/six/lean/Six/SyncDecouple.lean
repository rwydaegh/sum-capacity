import Six.HeatShift
import Six.TransportPartner
import Six.FineBlockNoise
import Six.FineBlockCoupling
import Mathlib.MeasureTheory.Group.Convolution

/-! # Separating Gaussian noise from a correlated displacement

The Gaussian may depend on the displacement. Only its independence of
the original signal and side observation is required. The reference
measure for the signal is arbitrary. All KL divergences are in nats.
-/

noncomputable section
namespace Six.SyncDecouple
open MeasureTheory ProbabilityTheory InformationTheory Letters.Channel
open GaussianInputs HeatShift
open scoped ENNReal

variable {Ω B : Type} [MeasurableSpace Ω] [MeasurableSpace B] {n : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {F D Z : Ω → Space n}
    {Y : Ω → B} {s K T : ℝ} {A : Space n ≃L[ℝ] Space n}

/-- Independent isotropic continuation of any reference law. -/
def heat (Q : Measure (Space n)) (s : ℝ) := Q ∗ normal n s

instance heat_prob (Q : Measure (Space n)) [IsProbabilityMeasure Q] (s : ℝ) :
    IsProbabilityMeasure (heat Q s) := by unfold heat; infer_instance

/-- Noisy signal and unchanged side observation. -/
def reading (F D : Ω → Space n) (Y : Ω → B) (p : Ω × Space n) :=
  (F p.1 + D p.1 + p.2, Y p.1)

theorem reading_measurable (hF : Measurable F) (hD : Measurable D) (hY : Measurable Y) :
    Measurable (reading F D Y) :=
  (((hF.add hD).comp measurable_fst).add measurable_snd).prodMk (hY.comp measurable_fst)

private theorem rearrange {E : Type} [MeasurableSpace E]
    (P : Measure E) (Q R : Measure (Space n))
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure R] :
    MeasurePreserving (fun z : (E × Space n) × Space n => ((z.1.1,z.2),z.1.2))
      ((P.prod Q).prod R) ((P.prod R).prod Q) :=
  ((measurePreserving_prodAssoc P R Q).symm MeasurableEquiv.prodAssoc).comp
    (((MeasurePreserving.id P).prod Measure.measurePreserving_swap).comp
      (measurePreserving_prodAssoc P Q R))

/-- The extra observation exposes at most the energy of the displacement
in noise units. The side variable need not have finite entropy. -/
theorem exposure (hF : Measurable F) (hD : Measurable D) (hY : Measurable Y)
    (hZ : Measurable Z) (hs : 0 < s) (hi : Integrable (fun ω => ‖D ω‖^2) μ)
    (γ : Measure (Space n)) [IsProbabilityMeasure γ]
    (h0 : μ.map (fun ω => ((F ω,Y ω), Z ω)) = (μ.map (fun ω => (F ω,Y ω))).prod γ) :
    let P := μ.prod (normal n s)
    let L := reading F D Y
    klDiv (P.map (fun p => (L p, Z p.1))) ((P.map L).prod γ) ≤
      ENNReal.ofReal ((∫ ω, ‖D ω‖^2 ∂μ)/(2*s)) := by
  intro P L
  let R := μ.map (fun ω => (F ω,Y ω))
  let G := normal n s
  let U := fun p : (Space n × B) × Space n => (p.1.1 + p.2,p.1.2)
  let V := fun p : ((Space n × B) × Space n) × Space n =>
    ((p.1.1.1+p.2,p.1.1.2),p.1.2)
  have hU : Measurable U := by unfold U; fun_prop
  have hV : Measurable V := by unfold V; fun_prop
  have : IsProbabilityMeasure R := by unfold R; infer_instance
  have hprod : ((R.prod γ).prod G).map V = ((R.prod G).map U).prod γ := by
    have hu : MeasurePreserving U (R.prod G) ((R.prod G).map U) := ⟨hU,rfl⟩
    exact ((hu.prod (MeasurePreserving.id γ)).comp (rearrange R γ G)).map_eq
  have he := coupled_normal μ (R.prod γ) ((hF.prodMk hY).prodMk hZ) hD hs hi
  rw [h0, show μ.map (fun ω => (F ω,Y ω)) = R from rfl, klDiv_self, zero_add] at he
  have hm := (klDiv_map_le _ _ hV).trans he
  have hmap : ((μ.prod G).map (fun p => (((F p.1,Y p.1),Z p.1),D p.1+p.2))).map V =
      P.map (fun p => (L p,Z p.1)) := by
    rw [Measure.map_map hV (by fun_prop)]
    simp only [Function.comp_def, V, L, reading, add_assoc]
    rfl
  change klDiv (((μ.prod G).map (fun p => (((F p.1,Y p.1),Z p.1),D p.1+p.2))).map V)
    (((R.prod γ).prod G).map V) ≤ _ at hm
  rw [hmap, hprod] at hm
  have hn := congrArg Measure.snd h0
  rw [Measure.snd_map_prodMk (hF.prodMk hY) hZ, Measure.snd_prod] at hn
  have hq := information_le (P.map (fun p => (L p,Z p.1))) ((R.prod G).map U)
  have hl : Measurable L := reading_measurable hF hD hY
  have hz : Measurable (fun p : Ω × Space n => Z p.1) := hZ.comp measurable_fst
  rw [Measure.fst_map_prodMk hl hz, Measure.snd_map_prodMk hl hz] at hq
  have hn' : P.map (fun p => Z p.1) = γ := by
    change P.map (Z ∘ Prod.fst) = _
    rw [← Measure.map_map hZ measurable_fst, ← Measure.fst, Measure.fst_prod, hn]
  rw [hn'] at hq
  exact hq.trans hm

/-- Conditional transport for a covariance factor with squared norm at most K. -/
theorem separate (hY : Measurable Y) (hZ : Measurable Z)
    (hK : 0 ≤ K) (hA : ∀ x, ‖A x‖^2 ≤ K*‖x‖^2) (hT : 0 ≤ T)
    (hk : klDiv (μ.map (fun ω => (Y ω,Z ω))) ((μ.map Y).prod (HeatShift.noise A)) ≤ ENNReal.ofReal T) :
    ∃ κ : Kernel Ω (Space n), IsMarkovKernel κ ∧
      (μ ⊗ₘ κ).map (fun p => (Y p.1,p.2)) = (μ.map Y).prod (HeatShift.noise A) ∧
      Integrable (fun p => ‖p.2-Z p.1‖^2) (μ ⊗ₘ κ) ∧
      (∫ p, ‖p.2-Z p.1‖^2 ∂μ ⊗ₘ κ) ≤ K*(2*T) := by
  obtain ⟨κ, hκ, hj, hc⟩ := (VectorTransport.covariance A).partner (by fun_prop) μ hY hZ
  let c (p : Ω × Space n) := ‖p.2-Z p.1‖^2
  have hm : Measurable c := by unfold c; fun_prop
  have hn : 0 ≤ᵐ[μ ⊗ₘ κ] c := ae_of_all _ fun _ => sq_nonneg _
  have hb : (∫⁻ p, ENNReal.ofReal (c p) ∂μ ⊗ₘ κ) ≤ ENNReal.ofReal (K*(2*T)) := by
    refine le_trans (b := ∫⁻ p, ENNReal.ofReal K *
      ENNReal.ofReal (‖A.symm (Z p.1 - p.2)‖^2) ∂μ ⊗ₘ κ) ?_ ?_
    · apply lintegral_mono
      intro p
      dsimp only
      rw [← ENNReal.ofReal_mul hK]
      apply ENNReal.ofReal_le_ofReal
      unfold c
      rw [norm_sub_rev]
      simpa only [A.apply_symm_apply] using hA (A.symm (Z p.1 - p.2))
    · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.ofReal_mul hK,
        ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2), ENNReal.ofReal_ofNat]
      exact mul_le_mul_right (hc.trans (mul_le_mul_right hk 2)) _
  have hi : Integrable c (μ ⊗ₘ κ) :=
    ⟨hm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hn).mpr
      (lt_of_le_of_lt hb ENNReal.ofReal_lt_top)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn,
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at hb
  exact ⟨κ,hκ,hj,hi,hb⟩

theorem heat_twice (Q : Measure (Space n)) (hs : 0 < s) :
    heat (heat Q s) s = heat Q (2*s) := by
  have he : mix (n := n) 1 = fun z => z.1 + z.2 := by funext z; simp [mix]
  have hg : normal n s ∗ normal n s = normal n (2*s) := by
    simpa only [Measure.conv, he, one_pow, one_mul, two_mul] using
      (mix_law (n := n) 1 hs.le hs.le).map_eq
  rw [heat, heat, heat, Measure.conv_assoc, hg]

/-- Add noise to the first coordinate of a joint law. -/
def addNoise (P : Measure (Space n × B)) (G : Measure (Space n)) :=
  (P.prod G).map (fun z => (z.1.1 + z.2,z.1.2))

omit [IsProbabilityMeasure μ] in
theorem addNoise_map (hF : Measurable F) (hY : Measurable Y)
    (G : Measure (Space n)) [IsProbabilityMeasure G] :
    addNoise (μ.map (fun ω => (F ω,Y ω))) G = observation μ F Y G := by
  have h := Measure.map_prod_map μ G (hF.prodMk hY) measurable_id
  rw [Measure.map_id] at h
  rw [addNoise, h, Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

theorem addNoise_add (P : Measure (Space n × B)) [IsProbabilityMeasure P]
    (G H : Measure (Space n)) [IsProbabilityMeasure G] [IsProbabilityMeasure H] :
    addNoise (addNoise P G) H = addNoise P (G ∗ H) := by
  let a := fun z : (Space n × B) × Space n => (z.1.1+z.2,z.1.2)
  have ha : Measurable a := by unfold a; fun_prop
  have hm : MeasurePreserving a (P.prod G) (addNoise P G) := ⟨ha,rfl⟩
  have hs : MeasurePreserving (fun z : Space n × Space n => z.1+z.2) (G.prod H) (G ∗ H) :=
    ⟨measurable_fst.add measurable_snd,rfl⟩
  have hl := hm.prod (MeasurePreserving.id H)
  have hr := ((MeasurePreserving.id P).prod hs).comp (measurePreserving_prodAssoc P G H)
  change ((addNoise P G).prod H).map a = (P.prod (G ∗ H)).map a
  rw [← hl.map_eq, ← hr.map_eq, Measure.map_map ha hl.measurable,
    Measure.map_map ha hr.measurable]
  congr 1
  funext z
  exact Prod.ext (add_assoc _ _ _) rfl

/-- Change a dependent summand to an independent Gaussian, then continue
by heat s. The cost of the transport is paid only in this last step. -/
theorem replace (hF : Measurable F) (hY : Measurable Y) (hZ : Measurable Z)
    (Q : Measure (Space n)) [IsProbabilityMeasure Q] (hs : 0 < s)
    (hK : 0 ≤ K) (hA : ∀ x, ‖A x‖^2 ≤ K*‖x‖^2) (hT : 0 ≤ T)
    (hk : klDiv (μ.map (fun ω => ((F ω,Y ω),Z ω)))
      ((μ.map (fun ω => (F ω,Y ω))).prod (HeatShift.noise A)) ≤ ENNReal.ofReal T) :
    klDiv (addNoise (addNoise (μ.map (fun ω => (F ω,Y ω))) (HeatShift.noise A)) (normal n s))
      ((heat Q s).prod (μ.map Y)) ≤
      klDiv (μ.map (fun ω => (F ω+Z ω,Y ω))) (Q.prod (μ.map Y)) +
        ENNReal.ofReal (K*(2*T)/(2*s)) := by
  obtain ⟨κ,hκ,hj,hi,hc⟩ := separate (hF.prodMk hY) hZ hK hA hT hk
  let P := μ ⊗ₘ κ
  let X (z : Ω × Space n) := F z.1 + Z z.1
  let X' (z : Ω × Space n) := F z.1 + z.2
  let V (z : Ω × Space n) := Y z.1
  have hx : Measurable X := (hF.add hZ).comp measurable_fst
  have hx' : Measurable X' := (hF.comp measurable_fst).add measurable_snd
  have hv : Measurable V := hY.comp measurable_fst
  have he (z : Ω × Space n) : X' z - X z = z.2 - Z z.1 := by
    exact add_sub_add_left_eq_sub _ _ _
  have hp : MeasurePreserving Prod.fst P μ := ⟨measurable_fst, Measure.fst_compProd _ _⟩
  have hvp : P.map V = μ.map Y := by
    change P.map (Y ∘ Prod.fst) = _
    rw [← Measure.map_map hY measurable_fst, hp.map_eq]
  have hx1 : P.map (fun z => (X z, V z)) = μ.map (fun ω => (F ω + Z ω,Y ω)) := by
    change P.map ((fun ω => (F ω + Z ω,Y ω)) ∘ Prod.fst) = _
    have hh : Measurable (fun ω => (F ω + Z ω,Y ω)) := (hF.add hZ).prodMk hY
    rw [← Measure.map_map hh measurable_fst, hp.map_eq]
  have hx2 : P.map (fun z => (X' z,V z)) =
      addNoise (μ.map (fun ω => (F ω,Y ω))) (HeatShift.noise A) := by
    rw [addNoise, ← hj, Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  have hi' : Integrable (fun z => ‖X' z-X z‖^2) P := by simp_rw [he]; exact hi
  have h := conditional_shift P Q hx hx' hv hs hi'
  dsimp only at h
  rw [← addNoise_map hx' hv, hx2, hx1, hvp] at h
  simp_rw [he] at h
  exact h.trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal
    (div_le_div_of_nonneg_right hc (by positivity))))

private theorem interleave (P : Measure (Space n × B)) [IsProbabilityMeasure P]
    (γ : Measure (Space n)) [IsProbabilityMeasure γ] (hs : 0 < s) :
    addNoise (addNoise (addNoise P (normal n s)) γ) (normal n s) =
      addNoise P (heat γ (2*s)) := by
  rw [addNoise_add P, addNoise_add P, Measure.conv_comm (normal n s) γ, ← heat_twice γ hs]
  rfl

/-- Gaussian separation for arbitrary input laws. Y can contain the
output of the other blocks. The matrix factor A may have unequal scales
on the two blocks of F. -/
theorem decouple (hF : Measurable F) (hD : Measurable D) (hY : Measurable Y)
    (hZ : Measurable Z) (hs : 0 < s) (hi : Integrable (fun ω => ‖D ω‖^2) μ)
    (hK : 0 ≤ K) (hA : ∀ x, ‖A x‖^2 ≤ K*‖x‖^2)
    (h0 : μ.map (fun ω => ((F ω,Y ω), Z ω)) =
      (μ.map (fun ω => (F ω,Y ω))).prod (HeatShift.noise A))
    (Q : Measure (Space n)) [IsProbabilityMeasure Q] :
    klDiv (observation μ (F+D) Y (heat (HeatShift.noise A) (2*s)))
      ((heat Q (2*s)).prod (μ.map Y)) ≤
      klDiv (μ.map (fun ω => (F ω+D ω+Z ω,Y ω))) (Q.prod (μ.map Y)) +
        ENNReal.ofReal (K*(∫ ω, ‖D ω‖^2 ∂μ)/(2*s^2)) := by
  let G := normal n s
  let P := μ.prod G
  let X (z : Ω × Space n) := F z.1 + D z.1 + z.2
  let V (z : Ω × Space n) := Y z.1
  let Z' (z : Ω × Space n) := Z z.1
  let X₀ (ω : Ω) := F ω+D ω+Z ω
  have hx : Measurable X := ((hF.add hD).comp measurable_fst).add measurable_snd
  have hv : Measurable V := hY.comp measurable_fst
  have hz : Measurable Z' := hZ.comp measurable_fst
  have hx₀ : Measurable X₀ := (hF.add hD).add hZ
  have hstart := conditional_shift μ Q hx₀ hx₀ hY hs
    (by simpa only [sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0)] using
      (integrable_const (μ := μ) (0 : ℝ)))
  dsimp only at hstart
  simp only [sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0), integral_zero, zero_div,
    ENNReal.ofReal_zero, add_zero] at hstart
  have hk := exposure hF hD hY hZ hs hi _ h0
  have hd : 0 ≤ ∫ ω, ‖D ω‖^2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  have h := replace (μ := P) hx hv hz (heat Q s) hs hK hA (div_nonneg hd (by positivity)) hk
  have hy : P.map V = μ.map Y := by
    change (μ.prod G).map (Y ∘ Prod.fst) = _
    rw [← Measure.map_map hY measurable_fst, ← Measure.fst, Measure.fst_prod]
  have hj : P.map (fun z => (X z + Z' z,V z)) = observation μ X₀ Y G := by
    unfold HeatShift.observation P
    congr 1
    funext z
    exact Prod.ext (add_right_comm _ _ _) rfl
  have hl : P.map (fun z => (X z,V z)) =
      addNoise (μ.map (fun ω => ((F+D) ω,Y ω))) (normal n s) :=
    (addNoise_map (hF.add hD) hY (normal n s)).symm
  rw [hl, interleave _ _ hs, addNoise_map (hF.add hD) hY, heat_twice Q hs, hy, hj] at h
  refine h.trans (add_le_add hstart (le_of_eq ?_))
  congr 1
  ring

/-- Change from ordinary KL to the doubled entropy convention. The
common entropy H of the side observation cancels. -/
theorem psi_transfer {a c : ℝ≥0∞} {r : ℝ} (H : ℝ) (ha : a ≠ ∞)
    (hr : 0 ≤ r) (hc : c ≤ a + ENNReal.ofReal (r/2)) :
    H - 2*a.toReal ≤ H - 2*c.toReal + r := by
  have hu := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ha, ENNReal.ofReal_ne_top⟩) hc
  rw [ENNReal.toReal_add ha ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (by positivity)] at hu
  linarith

/-- The entropy comparison with penalty K times the displacement energy
divided by the square of the smoothing variance. -/
theorem decouple_real (hF : Measurable F) (hD : Measurable D) (hY : Measurable Y)
    (hZ : Measurable Z) (hs : 0 < s) (hi : Integrable (fun ω => ‖D ω‖^2) μ)
    (hK : 0 ≤ K) (hA : ∀ x, ‖A x‖^2 ≤ K*‖x‖^2)
    (h0 : μ.map (fun ω => ((F ω,Y ω), Z ω)) =
      (μ.map (fun ω => (F ω,Y ω))).prod (HeatShift.noise A))
    (Q : Measure (Space n)) [IsProbabilityMeasure Q] (H : ℝ)
    (hf : klDiv (μ.map (fun ω => (F ω+D ω+Z ω,Y ω))) (Q.prod (μ.map Y)) ≠ ∞) :
    H - 2*(klDiv (μ.map (fun ω => (F ω+D ω+Z ω,Y ω))) (Q.prod (μ.map Y))).toReal ≤
      H - 2*(klDiv (observation μ (F+D) Y (heat (HeatShift.noise A) (2*s)))
        ((heat Q (2*s)).prod (μ.map Y))).toReal + K*(∫ ω, ‖D ω‖^2 ∂μ)/s^2 := by
  have hd : 0 ≤ ∫ ω, ‖D ω‖^2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  apply psi_transfer H hf (by positivity)
  refine (decouple hF hD hY hZ hs hi hK hA h0 Q).trans_eq ?_
  congr 2
  ring

section Sources

variable {Ξ C : Type} [MeasurableSpace Ξ] [MeasurableSpace C] {W : Ω → C}

/-- The first source, including the independent noise of the side
observation, can be combined with W by any measurable rule. Independence
of Z and W implies the product marginal required for separation. -/
theorem source_independent (ν : Measure Ξ) [IsProbabilityMeasure ν]
    (hW : Measurable W) (hZ : Measurable Z)
    {L : Ξ × C → B} (hL : Measurable L) (γ : Measure (Space n)) [IsProbabilityMeasure γ]
    (hwz : μ.map (fun ω => (W ω,Z ω)) = (μ.map W).prod γ) :
    (ν.prod μ).map (fun p => (L (p.1,W p.2),Z p.2)) =
      ((ν.prod μ).map (fun p => L (p.1,W p.2))).prod γ := by
  have hw : MeasurePreserving W μ (μ.map W) := ⟨hW,rfl⟩
  have hp := (MeasurePreserving.id ν).prod hw
  have hz : MeasurePreserving (fun ω => (W ω,Z ω)) μ ((μ.map W).prod γ) :=
    ⟨hW.prodMk hZ,hwz⟩
  have h₁ := ((measurePreserving_prodAssoc ν (μ.map W) γ).symm MeasurableEquiv.prodAssoc).comp
    ((MeasurePreserving.id ν).prod hz)
  have hl : MeasurePreserving L (ν.prod (μ.map W)) ((ν.prod μ).map (fun p => L (p.1,W p.2))) := by
    refine ⟨hL,?_⟩
    rw [← hp.map_eq, Measure.map_map hL hp.measurable]
    rfl
  exact ((hl.prod (MeasurePreserving.id γ)).comp h₁).map_eq

end Sources

section Diagonal

open HeatBlocks

variable {ι : Type} [Fintype ι] (e : OrthonormalBasis ι ℝ (Space n)) (k p : ι → ℝ)

theorem heat_diagonal (hk : ∀ i, 0 ≤ k i) (hs : 0 ≤ s) :
    heat (HeatBlocks.gaussian e k) s = HeatBlocks.gaussian e (fun i => k i+s) := by
  rw [heat, ← FineBlock.gaussian_const e s]
  exact (FineBlock.gaussian_add e k (fun _ => s) hk (fun _ => hs)).map_eq

/-- The diagonal covariance form, allowing separate variances for all
coordinates. The constant K can be the larger of the two block variances. -/
theorem diagonal (hF : Measurable F) (hD : Measurable D) (hY : Measurable Y)
    (hZ : Measurable Z) (hs : 0 < s) (hi : Integrable (fun ω => ‖D ω‖^2) μ)
    (hK : 0 ≤ K) (hk : ∀ i, 0 < k i) (hub : ∀ i, k i ≤ K) (hp : ∀ i, 0 ≤ p i)
    (h0 : μ.map (fun ω => ((F ω,Y ω), Z ω)) =
      (μ.map (fun ω => (F ω,Y ω))).prod (HeatBlocks.gaussian e k))
    (H : ℝ)
    (hf : klDiv (μ.map (fun ω => (F ω+D ω+Z ω,Y ω)))
      ((HeatBlocks.gaussian e (fun i => p i+k i)).prod (μ.map Y)) ≠ ∞) :
    H - 2*(klDiv (μ.map (fun ω => (F ω+D ω+Z ω,Y ω)))
      ((HeatBlocks.gaussian e (fun i => p i+k i)).prod (μ.map Y))).toReal ≤
      H - 2*(klDiv (observation μ (F+D) Y (HeatBlocks.gaussian e (fun i => k i+2*s)))
        ((HeatBlocks.gaussian e (fun i => p i+(k i+2*s))).prod (μ.map Y))).toReal +
        K*(∫ ω, ‖D ω‖^2 ∂μ)/s^2 := by
  let L : Space n ≃L[ℝ] Space n := ContinuousLinearEquiv.equivOfInverse
    (rootMap e k) (inverseRoot e k) (inv_rootMap e k hk) (rootMap_inv e k hk)
  have hb : ∀ x, ‖L x‖^2 ≤ K*‖x‖^2 := FineBlock.root_sq_le e k hk hub
  have h := decouple_real hF hD hY hZ hs hi hK hb h0 _ H hf
  rw [show HeatShift.noise L = HeatBlocks.gaussian e k from rfl,
    heat_diagonal e k (fun i => (hk i).le) (by positivity),
    heat_diagonal e (fun i => p i+k i) (fun i => add_nonneg (hp i) (hk i).le)
      (by positivity)] at h
  simpa only [add_assoc] using h

end Diagonal

end Six.SyncDecouple
