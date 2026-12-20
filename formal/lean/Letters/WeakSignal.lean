import Letters.WeakScale
import Letters.OutputMoments
import Letters.RadialMoment

/-! The reference experiment for the two projected outputs, and the
passage from their laws to a bound on the clipped weaker input. -/
noncomputable section

namespace Letters.WeakSignal
open Real MeasureTheory ProbabilityTheory Filter ScalarMoments OutputMoments
open scoped NNReal RealInnerProductSpace

abbrev Sample := (ℝ × ℝ) × ℝ

def law (s : ℝ) (K : ℕ) :=
  ((gaussianReal 0 1).prod (gaussianReal 0 (1/s).toNNReal)).prod
    (gaussianReal 0 (1/s^K).toNNReal)

instance prob (s : ℝ) (K : ℕ) : IsProbabilityMeasure (law s K) := by
  unfold law
  infer_instance

def x (z : Sample) := z.1.1
def y (z : Sample) := z.1.2

theorem xl (s : ℝ) (K : ℕ) : HasLaw x (gaussianReal 0 1) (law s K) :=
  (measurePreserving_fst.comp measurePreserving_fst).hasLaw

theorem yl (s : ℝ) (K : ℕ) : HasLaw y (gaussianReal 0 (1/s).toNNReal) (law s K) :=
  (measurePreserving_snd.comp measurePreserving_fst).hasLaw

theorem zl (s : ℝ) (K : ℕ) :
    HasLaw Prod.snd (gaussianReal 0 (1/s^K).toNNReal) (law s K) :=
  measurePreserving_snd.hasLaw

theorem indep (s : ℝ) (K : ℕ) : IndepFun x y (law s K) := by
  rw [indepFun_iff_map_prod_eq_prod_map_map (xl s K).aemeasurable (yl s K).aemeasurable,
    (xl s K).map_eq,(yl s K).map_eq]
  exact measurePreserving_fst.map_eq

theorem capped {s : ℝ} (hs : 1 ≤ s) : ((1/s).toNNReal : ℝ) ≤ 3 := by
  have hp := zero_lt_one.trans_le hs
  rw [coe_toNNReal _ (by positivity)]
  exact (div_le_self zero_le_one hs).trans (by norm_num)

variable {T Ω : Type*} [MeasurableSpace Ω] {l : Filter T} {N : T → ℝ}
    {a b : ℝ} {K k : ℕ}

def reference (h : ∀ t, 1 ≤ N t) (K k : ℕ) (a b : ℝ) : Experiment T Sample a b k where
  law t := law (N t) K
  prob _ := inferInstance
  X _ := x
  Y _ := y
  Z₁ _ := Prod.snd
  Z₂ _ := Prod.snd
  xmom _ := through ⟨_,xl _ _,by norm_num⟩ _
  ymom t := through ⟨_,yl _ _,capped (h t)⟩ _
  zmom₁ t := through ⟨_,zl _ _,capped (one_le_pow₀ (h t))⟩ _
  zmom₂ t := through ⟨_,zl _ _,capped (one_le_pow₀ (h t))⟩ _
  inputs _ := indep _ _
  noise₁ _ := indepFun_prod (measurable_fst.add (measurable_snd.const_mul a)) measurable_id
  noise₂ _ := indepFun_prod (measurable_snd.add (measurable_fst.const_mul b)) measurable_id

theorem normalized {s σ : ℝ} (hs : 0 < s) (hσ : |σ| = 1) (K : ℕ) :
    HasLaw (fun ω => (σ*√s)*y ω) (gaussianReal 0 1) (law s K) := by
  have h := gaussianReal_const_mul (yl s K) (σ*√s)
  have he : σ^2 = 1 := by rw [← sq_abs, hσ, one_pow]
  rw [mul_zero] at h
  convert h using 2
  apply NNReal.eq
  change (1:ℝ) = (σ*√s)^2 * ((1/s).toNNReal : ℝ)
  rw [mul_pow,he,sq_sqrt hs.le,coe_toNNReal _ (by positivity)]
  field_simp

def ref₁ (a : ℝ) (z : Sample) := x z + a*y z + z.2
def ref₂ (b : ℝ) (z : Sample) := y z + b*x z + z.2

/-- U and V are the projections before clipping, on the same scale
as the two noisy outputs of the experiment p. -/
def Tests (p : Experiment T Ω a b k) (U V : T → Ω → ℝ) (K : ℕ) (N : T → ℝ) (t : T) : Prop :=
  Conditions (N t ^ K) (p.law t) (fun ω => p.X t ω + a*p.Y t ω + p.Z₁ t ω)
    (U t) (p.Z₁ t) (law (N t) K) (ref₁ a) ∧
  Conditions (N t ^ K) (p.law t) (fun ω => p.Y t ω + b*p.X t ω + p.Z₂ t ω)
    (V t) (p.Z₂ t) (law (N t) K) (ref₂ b)

theorem moments (p : Experiment T Ω a b k) {U V : T → Ω → ℝ}
    (hK : 200 ≤ K) (hk : k ≤ 2*((K+7)/8)) (h : ∀ t, 1 ≤ N t)
    (hN : Tendsto N l atTop) (hab : |a*b| < 1)
    (hz₁ : ∀ t, HasLaw (p.Z₁ t) (gaussianReal 0 (1/(N t)^K).toNNReal) (p.law t))
    (hz₂ : ∀ t, HasLaw (p.Z₂ t) (gaussianReal 0 (1/(N t)^K).toNNReal) (p.law t))
    (ht : ∀ᶠ t in l, Tests p U V K N t)
    {σ : T → ℝ} (hs : ∀ t, |σ t| = 1) :
    ∀ᶠ t in l, ∀ j ≤ k,
      |(∫ ω, ((σ t * √(N t))*p.Y t ω)^j ∂p.law t) - Truncation.gaussian j| ≤
        WeakScale.err K (N t) := by
  have hp : Tendsto (fun t => N t ^ K) l atTop :=
    (tendsto_pow_atTop (by omega : K ≠ 0)).comp hN
  have h₁ := OutputMoments.close k hp p.prob (fun t => prob (N t) K) (ht.mono fun _ h' => h'.1)
  have h₂ := OutputMoments.close k hp p.prob (fun t => prob (N t) K) (ht.mono fun _ h' => h'.2)
  refine WeakScale.weak_input p (reference h K k a b) hK hk hN hab ?_ ?_ ?_
    (profiles_eq hz₂ hz₁) (profiles_eq (fun t => zl (N t) K) hz₁)
    (profiles_eq (fun t => zl (N t) K) hz₁) h₁ h₂ hs ?_
  · exact bounded k (Eventually.of_forall fun t => ⟨_,xl (N t) K,by norm_num⟩)
  · exact bounded k (Eventually.of_forall fun t => ⟨_,yl (N t) K,capped (h t)⟩)
  · exact bounded k (Eventually.of_forall fun t => ⟨_,hz₁ t,capped (one_le_pow₀ (h t))⟩)
  · exact Eventually.of_forall fun t => normalized (zero_lt_one.trans_le (h t)) (hs t) K

theorem small_error (hN : Tendsto N l atTop) (hK : 0 < K) (k : ℕ) :
    ∀ᶠ t in l, WeakScale.err K (N t) ≤ exp (-(k : ℝ) / 16) := by
  have hp := (tendsto_pow_atTop hK.ne').comp hN
  have ht := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 3/50)).comp hp
  simpa only [WeakScale.err,neg_div,Function.comp_def] using
    ht.eventually (gt_mem_nhds (exp_pos (-(k:ℝ) / 16))) |>.mono (fun _ h => h.le)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

abbrev Axis (E : Type*) [Norm E] := {u : E // ‖u‖ = 1}

/-- This filter keeps the constants uniform in the direction. Each
experiment can include both public state and power as part of t. -/
def along (l : Filter T) (E : Type*) [Norm E] := comap (Prod.fst : T × Axis E → T) l

def Estimates {ι : Type*} [Fintype ι] (k : ℕ) (w : ι → ℝ) (x : ι → E) : Prop :=
  let R := √(k : ℝ) / 4
  let y := fun i => if R < ‖x i‖ then (0 : E) else x i
  (∑ i, w i * (if R < ‖x i‖ then 1 + ‖x i‖ ^ 4 else 0)) +
    ‖∑ i, w i • y i‖ ≤ exp (-(k : ℝ) / 4096) ∧
  ∀ v : E, log (∑ i, w i * exp ⟪v, y i - ∑ j, w j • y j⟫) ≤
    (1 + exp (-(k : ℝ) / 4096)) * ‖v‖ ^ 2 / 2

/-- Two output estimates imply the radial tail and centered exponential
moment bounds for a finite input law. Its support can change with t. -/
theorem inside (p : Experiment (T × Axis E) Ω a b k)
    {U V : T × Axis E → Ω → ℝ}
    (hK : 262144 ≤ K) (hk : k = 2*((K+7)/8)) (hd : 128*Module.finrank ℝ E ≤ K)
    (h : ∀ t, 1 ≤ N t) (hN : Tendsto N l atTop) (hab : |a*b| < 1)
    (hz₁ : ∀ t, HasLaw (p.Z₁ t) (gaussianReal 0 (1/(N t.1)^K).toNNReal) (p.law t))
    (hz₂ : ∀ t, HasLaw (p.Z₂ t) (gaussianReal 0 (1/(N t.1)^K).toNNReal) (p.law t))
    (ht : ∀ᶠ t in along l E, Tests p U V K (fun z => N z.1) t)
    {σ : T → ℝ} (hs : ∀ t, |σ t| = 1)
    {ι : T → Type*} [∀ t, Fintype (ι t)]
    (w : ∀ t, ι t → ℝ) (x : ∀ t, ι t → E)
    (hw : ∀ t i, 0 ≤ w t i) (hm : ∀ t, ∑ i, w t i = 1)
    (hrep : ∀ t (u : Axis E), ∀ j ≤ k,
      ∑ i, w t i * ⟪u.val, x t i⟫^j =
        ∫ ω, ((σ t * √(N t))*p.Y (t,u) ω)^j ∂p.law (t,u)) :
    ∀ᶠ t in l, Estimates k (w t) (x t) := by
  have hN' : Tendsto (fun z : T × Axis E => N z.1) (along l E) atTop :=
    hN.comp tendsto_comap
  have hh := moments p (by omega : 200 ≤ K) hk.le (fun t => h t.1) hN' hab
    hz₁ hz₂ ht (σ := fun z => σ z.1) (fun z => hs z.1)
  unfold along at hh
  rw [eventually_comap] at hh
  filter_upwards [hh,small_error hN (by omega : 0 < K) k] with t hu he
  have hn := zero_lt_one.trans_le (h t)
  refine RadialMoment.inside_ball (hw t) (hm t) (by rw [hk]; exact even_two_mul _)
    (by omega) (by omega) (by unfold WeakScale.err; positivity) he ?_
  intro u hn' j _ hj
  rw [hrep t ⟨u,hn'⟩ j hj]
  exact hu (t,⟨u,hn'⟩) rfl j hj

end Letters.WeakSignal
