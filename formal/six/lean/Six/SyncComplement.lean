import Six.SyncEndpoint
import Six.SyncLimits
import Six.SyncSeparation
import Six.Comparison
import Six.SyncRows

/-! Keeping a strict displacement margin in the three-block comparison.
The fixed constants are chosen before the requested accuracy. The error
budget for the projection can then shrink with that accuracy. -/

noncomputable section
namespace Six.SyncComplement
open Real Filter Set MeasureTheory
open scoped Topology

/-- Absorb the mixed square root from the conditional-variance estimate. -/
theorem variance {η M δ E W L₁ B : ℝ} (hη : 0 ≤ η) (hM : 0 ≤ M) (hB : 0 ≤ B)
    (h : η ≤ B * (√(η * M) + √(δ * (E + W) * L₁))) :
    η ≤ (B^2 + 2*B) * (M + √(δ * (E + W) * L₁)) := by
  rw [sqrt_mul hη] at h
  have hs := sq_nonneg (√η - B * √M)
  rw [sub_sq, sq_sqrt hη, mul_pow, sq_sqrt hM] at hs
  linarith only [h, hs, mul_nonneg hB hM,
    mul_nonneg (sq_nonneg B) (sqrt_nonneg (δ * (E + W) * L₁))]

/-- The factor on the right is fixed as omega tends to zero. -/
theorem complement {E W A U η L₀ L₁ σ δ ω B J F : ℝ}
    (hE : 0 ≤ E) (hW : 0 ≤ W) (hU : 0 ≤ U) (h₁ : 0 ≤ L₁)
    (hδ : 0 ≤ δ) (hω : 0 ≤ ω) (hB : 0 ≤ B) (hJ : 0 ≤ J)
    (hF : F = J*(1+B))
    (hσ : 4*F*σ^2 ≤ 1) (ht : F*δ ≤ ω)
    (hv : η ≤ B*(L₀ + σ^2*E + √(δ*(E+W)*L₁)))
    (hj : E + W + |A| ≤ J*(L₀ + σ^2*E + U + η)) :
    E + W + |A| ≤ 2*F*(L₀ + U + ω*L₁) := by
  have hf : 0 ≤ F := hF.symm ▸ mul_nonneg hJ (by positivity)
  have hc : E + W + |A| ≤ F * (L₀ + σ^2*E + U + √(δ*(E+W)*L₁)) := by
    rw [hF]
    linarith only [hj, mul_le_mul_of_nonneg_left hv hJ,
      mul_nonneg (mul_nonneg hJ hB) hU, mul_nonneg hJ (sqrt_nonneg (δ*(E+W)*L₁))]
  have hy : F * √(δ*(E+W)*L₁) ≤ (E+W)/4 + F*ω*L₁ := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, sq_sqrt (by positivity)]
    linarith only [sq_nonneg ((E+W)/4 - F*ω*L₁),
      mul_le_mul_of_nonneg_left ht (mul_nonneg (mul_nonneg hf (add_nonneg hE hW)) h₁)]
  linarith only [hc, hy, mul_le_mul_of_nonneg_right hσ hE, hW, abs_nonneg A]

/-- B and J bound the variance and joint estimates respectively.
K₀ bounds the covariance of W. G bounds the linear part of the speed
mismatch in the perturbation parameter. -/
structure Base where
  B : ℝ
  J : ℝ
  K₀ : ℝ
  G : ℝ
  hB : 0 ≤ B
  hJ : 0 < J
  hK : 0 ≤ K₀
  hG : 0 ≤ G

def Base.F (b : Base) := b.J * (1 + b.B)

theorem Base.pos (b : Base) : 0 < b.F :=
  mul_pos b.hJ (add_pos_of_pos_of_nonneg zero_lt_one b.hB)

def coeff (b : Base) (lam c₀ : ℝ) := 2*b.F*(lam+c₀)

/-- All choices in this record precede the choice of ε. -/
structure Margin (b : Base) where
  lam : ℝ
  c₀ : ℝ
  hlam : 0 < lam
  hc : 0 < c₀
  small : c₀ < (exp 1)⁻¹/2
  absorb : 4*b.F*(b.G*lam)^2 < 1
  price : coeff b lam c₀ ≤ 1/2
  mean : 2*b.K₀*coeff b lam c₀ ≤ (exp 1)⁻¹/4

/-- An additional upper limit on lambda can come from the clock estimates. -/
theorem choose_margin (b : Base) {cap : ℝ} (hc : 0 < cap) :
    ∃ m : Margin b, m.lam < cap := by
  have ha : ∀ᶠ u in 𝓝 (0 : ℝ), 4*b.F*(b.G*u)^2 < 1 :=
    (show ContinuousAt (fun u : ℝ => 4*b.F*(b.G*u)^2) 0 by fun_prop).eventually_lt
      continuousAt_const (by norm_num)
  have he : ContinuousAt (fun u => coeff b u u) 0 := by unfold coeff; fun_prop
  have hp := he.eventually_lt continuousAt_const
    (show coeff b 0 0 < 1/2 by norm_num [coeff])
  have hm := (continuousAt_const.mul he).eventually_lt continuousAt_const
    (show 2*b.K₀*coeff b 0 0 < (exp 1)⁻¹/4 by simp [coeff]; positivity)
  have H : ∀ᶠ u : ℝ in 𝓝[>] 0, ∃ m : Margin b, m.lam = u ∧ u < cap := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds ha, nhdsWithin_le_nhds hp,
      nhdsWithin_le_nhds hm, nhdsWithin_le_nhds (eventually_lt_nhds hc),
      nhdsWithin_le_nhds (eventually_lt_nhds (by positivity : 0 < (exp 1)⁻¹/2))]
      with u hu hua hup hum huc hue
    exact ⟨⟨u,u,hu,hu,hue,hua,hup.le,hum.le⟩,rfl,huc⟩
  obtain ⟨u,m,rfl,h⟩ := H.exists
  exact ⟨m,h⟩

variable {b : Base} (m : Margin b)

def Margin.c := m.c₀/4
def Margin.C := 2 * coeff b m.lam m.c₀
def Margin.ξ := (exp m.lam - 1)/2

theorem Margin.c_pos : 0 < m.c := div_pos m.hc (by norm_num)
theorem Margin.C_pos : 0 < m.C := by
  have := b.pos
  have := m.hlam
  have := m.hc
  unfold Margin.C coeff
  positivity

theorem Margin.ξ_pos : 0 < m.ξ :=
  div_pos (sub_pos.mpr (one_lt_exp_iff.mpr m.hlam)) (by norm_num)

theorem Margin.gap : 0 < (exp 1)⁻¹ - m.c ∧ ((exp 1)⁻¹ - m.c)*exp 1 < 1 := by
  constructor
  · unfold Margin.c
    linarith only [m.small,m.hc]
  · rw [sub_mul, inv_mul_cancel₀ (exp_ne_zero _)]
    exact sub_lt_self _ (mul_pos m.c_pos (exp_pos _))

/-- Choose the leakage of the projected loss, the two probe accuracies,
and the disclosure cost after the terminal accuracy has been fixed. -/
structure Accuracy {b : Base} (m : Margin b) (ε : ℝ) where
  ω : ℝ
  δ : ℝ
  δ' : ℝ
  K : ℝ
  hε : 0 < ε
  hε' : ε < 1
  hω : 0 < ω
  hδ : 0 < δ
  hδ' : 0 < δ'
  hK : 0 < K
  leakage : b.F*δ ≤ ω
  loss : ω < ε/4
  probe : δ' < ε/4
  probe' : δ' < m.c₀/4
  disclosure : 2/K < m.c₀/8

variable {ε : ℝ}

def choose_accuracy (hε : 0 < ε) (hε' : ε < 1) : Accuracy m ε := by
  have hf := b.pos
  have hc := m.hc
  refine ⟨ε/8, (ε/8)/b.F, min (ε/8) (m.c₀/8), 32/m.c₀,
    hε, hε', by positivity, by positivity, by positivity, by positivity, ?_, ?_, ?_, ?_, ?_⟩
  · rw [mul_div_cancel₀ _ hf.ne']
  · linarith
  · exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  · exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
  · rw [div_div_eq_mul_div]
    linarith

variable {m} (a : Accuracy m ε)

theorem retained {I : ℝ} (hi : 1-ε/4 ≤ I) :
    1-ε ≤ (1-a.ω)*(1-a.δ')*I := by
  have h₁ : 0 < 1-a.ω := by linarith only [a.hε',a.loss]
  have h₂ : 0 < 1-a.δ' := by linarith only [a.hε',a.probe]
  have h₃ : 0 < 1-ε/4 := by linarith only [a.hε']
  have hp : 1-ε/2 ≤ (1-a.ω)*(1-a.δ') := by
    linarith only [a.loss,a.probe,mul_pos a.hω a.hδ']
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hi (mul_pos h₁ h₂).le)
  linarith only [mul_le_mul_of_nonneg_right hp h₃.le, sq_nonneg ε, a.hε]

/-- Quantities measured along the path after disclosure. E is the
residual energy, W the smoothed marginal divergence, U the squared
cross covariance, A the signed integral, and η the integrated variance. -/
structure Split where
  E : ℝ
  W : ℝ
  U : ℝ
  A : ℝ
  η : ℝ
  σ : ℝ
  L₀ : ℝ
  L₁ : ℝ
  hE : 0 ≤ E
  hW : 0 ≤ W
  hU : 0 ≤ U
  hη : 0 ≤ η
  h₀ : 0 ≤ L₀
  h₁ : 0 ≤ L₁

def Split.M (x : Split) := x.L₀ + x.σ^2*x.E

structure Control {b : Base} {m : Margin b} {ε : ℝ} (a : Accuracy m ε) (x : Split) : Prop where
  speed : 4*b.F*x.σ^2 ≤ 1
  variance : x.η ≤ b.B*(x.M + √(a.δ*(x.E+x.W)*x.L₁))
  joint : x.E + x.W + |x.A| ≤ b.J*(x.M + x.U + x.η)

variable {a} {x : Split}

theorem Control.bound (H : Control a x) :
    x.E + x.W + |x.A| ≤ 2*b.F*(x.L₀ + x.U + a.ω*x.L₁) :=
  complement x.hE x.hW x.hU x.h₁ a.hδ.le a.hω.le b.hB b.hJ.le rfl
    H.speed a.leakage H.variance H.joint

theorem Control.residual (H : Control a x) :
    -(x.L₀+x.L₁) + m.lam*x.A ≤
      -m.c₀*(x.E+x.W) + coeff b m.lam m.c₀*x.U - (1-a.ω)*x.L₁ := by
  have he := mul_le_mul_of_nonneg_left H.bound (add_pos m.hlam m.hc).le
  have hp := mul_le_mul_of_nonneg_right m.price (add_nonneg x.h₀ (mul_nonneg a.hω.le x.h₁))
  unfold coeff at hp ⊢
  linarith only [he,hp,mul_le_mul_of_nonneg_left (le_abs_self x.A) m.hlam.le,
    mul_nonneg m.hc.le (abs_nonneg x.A),mul_nonneg m.hlam.le (add_nonneg x.hE x.hW),
    x.h₀,mul_nonneg a.hω.le x.h₁]

/-- Gain from the projected part of the square, with I denoting
the integral of the gain density over the chosen interval. -/
theorem projection {H P I : ℝ} (hH : 0 ≤ H) (hP : 0 < P) (hi : 1-ε/4 ≤ I)
    (hp : (1-a.δ')*H/P*I - a.δ'*(x.E+x.W) ≤ x.L₁) :
    (1-ε)/P*H - m.c₀/4*(x.E+x.W) ≤ (1-a.ω)*x.L₁ := by
  have hw : 0 ≤ 1 - a.ω := by linarith only [a.hε',a.loss]
  have h₁ := mul_le_mul_of_nonneg_left hp hw
  have h₂ := mul_le_mul_of_nonneg_right (retained a hi) (div_nonneg hH hP.le)
  have h₃ := mul_le_mul_of_nonneg_right a.probe'.le (add_nonneg x.hE x.hW)
  have h₄ := mul_nonneg (mul_pos a.hω a.hδ').le (add_nonneg x.hE x.hW)
  simp only [div_eq_mul_inv] at h₁ h₂ h₃ ⊢
  linarith only [h₁,h₂,h₃,h₄]

/-- At fixed heats, inputs to the last comparison. The starting and
ending entropy terms include their reference corrections. The signed
term and the full squared loss will be supplied by the path identity. -/
structure Estimates {b : Base} {m : Margin b} {ε : ℝ} (a : Accuracy m ε) (x : Split)
    (initial heated start finish shift terminal P H D U s κ I : ℝ) : Prop
    extends Control a x where
  power : 0 < P
  hot : 0 ≤ H
  centered : x.E ≤ D
  covariance : x.U ≤ 2*U + 2*b.K₀*(D-x.E)
  decouple : initial ≤ heated + κ*D/s^2
  smoothing : κ/s^2 ≤ m.c₀/8
  label : heated ≤ start + 2*D/a.K
  shift_bound : shift ≤ ((exp 1)⁻¹ + m.c₀/4)*x.E
  degrade : finish ≤ terminal
  gain : (1-a.δ')*H/P*I - a.δ'*(x.E+x.W) ≤ x.L₁
  window : 1-ε/4 ≤ I

variable {initial heated start finish shift terminal P H D U s κ I : ℝ}

theorem aggregate
    (e : Estimates a x initial heated start finish shift terminal P H D U s κ I)
    (flow : start = finish + shift - (x.L₀+x.L₁) + m.lam*x.A) :
    initial ≤ terminal - (1-ε)/P*H + ((exp 1)⁻¹-m.c)*D + m.C*U - m.c*x.W := by
  have hd := x.hE.trans e.centered
  have hμ := sub_nonneg.mpr e.centered
  have h₁ := mul_le_mul_of_nonneg_right e.smoothing hd
  have h₂ := mul_le_mul_of_nonneg_right a.disclosure.le hd
  have h₃ := mul_le_mul_of_nonneg_left e.covariance
    (show 0 ≤ coeff b m.lam m.c₀ by linarith only [show 0 < 2 * coeff b m.lam m.c₀ from m.C_pos])
  have h₄ := mul_le_mul_of_nonneg_right m.mean hμ
  have h₅ := mul_le_mul_of_nonneg_right m.small.le hμ
  have h₆ := projection e.hot e.power e.window e.gain
  have hl := e.decouple
  have hr := e.label
  rw [← div_mul_eq_mul_div] at hl hr
  unfold Margin.c Margin.C
  linarith only [hl,hr,e.degrade,e.shift_bound,flow,e.toControl.residual,h₁,h₂,h₃,h₄,h₅,h₆,
    mul_nonneg m.hc.le x.hW,mul_nonneg m.hc.le hμ]

section Joint
open SyncSeparation

/-- Component estimates on the fixed clock interval. N counts both
the separation error and the errors in the squared decay estimates. -/
structure Profiles (x : Split) (R : ℝ) where
  fast : ℝ → ℝ
  slow : ℝ → ℝ
  hR : 0 ≤ R
  fast_nn : ∀ w ∈ J, 0 ≤ fast w
  slow_nn : ∀ w ∈ J, 0 ≤ slow w
  integrable : IntegrableOn (gap slow fast) J
  mismatch : (∫ w in J, gap slow fast w) ≤ R*(x.M+x.U+x.η)
  fast_decay : ∀ u ∈ J, ∀ v ∈ J, u < v →
    fast v ≤ exp (-(9/10)*(v-u))*fast u + R*(x.M+x.U+x.η)
  slow_decay : ∀ u ∈ J, ∀ v ∈ J, u < v → exp (-(7/10)*(v-u))*slow u ≤ slow v
  low : x.E ≤ R*(x.U+x.η)
  marginal : x.W ≤ R*fast 0
  signed : |x.A| ≤ R*((∫ w in central, slow w) + (x.M+x.U+x.η))

theorem Split.M_nn (x : Split) : 0 ≤ x.M :=
  add_nonneg x.h₀ (mul_nonneg (sq_nonneg _) x.hE)

def jointFactor (R : ℝ) := 2*R*(1+10^6*R)

/-- The two decay rates control both the smoothed marginal and the
cost of accelerating the high clock. -/
theorem joint {R : ℝ} (p : Profiles x R) :
    x.E+x.W+|x.A| ≤ jointFactor R*(x.M+x.U+x.η) := by
  have hn := add_nonneg (add_nonneg x.M_nn x.hU) x.hη
  obtain ⟨hb,hr⟩ := separation_exact (mul_nonneg p.hR hn) p.fast_nn p.slow_nn
    p.integrable p.mismatch p.fast_decay p.slow_decay
    ((slow_integrable p.slow_decay).mono_set central_subset)
  have he := hb 0 ⟨le_rfl,log_nonneg (by norm_num)⟩
  unfold jointFactor
  linarith only [p.low,p.marginal,p.signed,mul_nonneg p.hR x.M_nn,
    mul_le_mul_of_nonneg_left he p.hR,mul_le_mul_of_nonneg_left hr p.hR]

theorem of_profiles {R V : ℝ} (p : Profiles x R) (hv : 0 ≤ V)
    (hB : V^2 + 2*V ≤ b.B) (hJ : jointFactor R ≤ b.J)
    (hs : 4*b.F*x.σ^2 ≤ 1)
    (hc : x.η ≤ V*(√(x.η*x.M) + √(a.δ*(x.E+x.W)*x.L₁))) : Control a x :=
  ⟨hs, (variance x.hη x.M_nn hv hc).trans
    (mul_le_mul_of_nonneg_right hB (add_nonneg x.M_nn (sqrt_nonneg _))),
    (joint p).trans (mul_le_mul_of_nonneg_right hJ
      (add_nonneg (add_nonneg x.M_nn x.hU) x.hη))⟩

end Joint

section Path
open Letters Letters.Channel Sync

/-- The second word is normalized. Undo that normalization only on
the finite-reference axes, where the residual displacement lives. -/
def axisPower (V : ℝ) : Axis → ℝ
  | .low P t T _ _ _ => p P T t * V
  | .high => 0

def AxisBound (m : Margin b) : Axis → Prop
  | .low P t T _ _ _ => 1/(p P T t+t) ≤ (exp 1)⁻¹ + m.c₀/4
  | .high => True

theorem shift_bound {n : ℕ} (L : Fin n → Axis) (Z : Word n)
    (hb : ∀ i, AxisBound m (L i)) :
    shiftPrice L Z ≤ ((exp 1)⁻¹ + m.c₀/4) *
      ∑ i, axisPower (energy Z.p Z.X i) (L i) := by
  rw [shiftPrice, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hE : 0 ≤ energy Z.p Z.X i :=
    Finset.sum_nonneg fun j _ => mul_nonneg (Z.p.nonneg j) (sq_nonneg _)
  have hi := hb i
  cases hL : L i with
  | high => simp [axisPower,Axis.displacement]
  | low P t T hP ht htT =>
    rw [hL] at hi
    exact mul_le_mul_of_nonneg_right ((sub_le_self _ (by positivity : 0 ≤ 1/(P+t))).trans hi)
      (mul_nonneg (p_pos hP ht htT).le hE)

/-- Data for the actual finite-input flow. No relation between its
starting and ending entropies is required as a hypothesis. -/
structure Path (m : Margin b) where
  n : ℕ
  L : Fin n → Axis
  X : Word n
  Z : Word n
  d : ℝ
  q : ℝ
  hd : 0 < d
  hdq : d ≤ q
  scale : ∀ i, AxisBound m (L i)

namespace Path

variable (y : Path m)

def entry := startingEntropy y.hd y.hdq m.lam y.L y.X y.Z
def exit := endingEntropy y.hd y.hdq m.lam y.L y.X
def signed := ∫ w in Ioi (log (y.d/y.q)), signedTerm y.hd y.hdq m.lam y.L y.X y.Z w
def loss := ∫ w in Ioi (log (y.d/y.q)),
  remainder (clocks (full y.hd y.hdq m.lam y.L)) y.X y.Z w
def power := ∑ i, axisPower (energy y.Z.p y.Z.X i) (y.L i)

end Path

/-- Component inputs for a word at the selected heats. H is the hot
conditional divergence, W the smoothed marginal divergence, D the initial
displacement power, U the original squared cross covariance. -/
structure Witness {b : Base} {m : Margin b} {ε : ℝ} (a : Accuracy m ε)
    (initial terminal P H D U W : ℝ) where
  path : Path m
  x : Split
  heated : ℝ
  s : ℝ
  κ : ℝ
  I : ℝ
  control : Control a x
  signed : path.signed = x.A
  orthogonal : path.loss = x.L₀+x.L₁
  energy : x.E = path.power
  marginal : x.W = W
  power : 0 < P
  hot : 0 ≤ H
  centered : x.E ≤ D
  covariance : x.U ≤ 2*U + 2*b.K₀*(D-x.E)
  decouple : initial ≤ heated + κ*D/s^2
  smoothing : κ/s^2 ≤ m.c₀/8
  label : heated ≤ path.entry + 2*D/a.K
  degrade : path.exit ≤ terminal
  gain : (1-a.δ')*H/P*I - a.δ'*(x.E+x.W) ≤ x.L₁
  window : 1-ε/4 ≤ I

/-- The synchronized bound from the finite-word endpoint identity,
label estimate, projection estimate, and complement controls. -/
theorem bound {W : ℝ} (w : Witness a initial terminal P H D U W) :
    initial ≤ terminal - (1-ε)/P*H + ((exp 1)⁻¹-m.c)*D + m.C*U - m.c*W := by
  have he : Estimates a w.x initial w.heated w.path.entry w.path.exit
      (shiftPrice w.path.L w.path.Z) terminal P H D U w.s w.κ w.I := by
    refine ⟨w.control,w.power,w.hot,w.centered,w.covariance,w.decouple,w.smoothing,
      w.label,?_,w.degrade,w.gain,w.window⟩
    rw [w.energy]
    exact shift_bound w.path.L w.path.Z w.path.scale
  rw [← w.marginal]
  apply aggregate he
  rw [← w.orthogonal, ← w.signed]
  exact endpoint_identity w.path.hd w.path.hdq m.lam w.path.L w.path.X w.path.Z

end Path

section Comparison
open Six.Comparison

/-- This is exactly the synchronized estimate used at one receiver,
including the separately estimated cross covariance. -/
theorem comparison_sync (k : Constants) (v : Reference) (f : Frame)
    (j : Row) (t : Heats) (o : Observation) (a : Accuracy m k.ε)
    (hc : k.c = m.c) (hl : k.lam = (exp 1)⁻¹-m.c)
    (w : Witness a
      (o.ψ - (j.n+f.nE)*log (t.q+t.d) - t.q/(t.q+t.d)*(o.highEnergy/t.q-(j.n+f.nE)))
      (o.terminalInfo-o.pilotLoss) (v.p+k.θ) o.hotLoss (v.g*j.T+j.EL) o.covSq o.highLoss)
    (hcov : m.C * o.covSq ≤ k.C₁*(k.γ*√v.g*f.u + v.g^2*(j.eB+k.θ*f.B))) :
    ∃ K ≥ 0,
      o.ψ - (j.n+f.nE)*log (t.q+t.d) - t.q/(t.q+t.d)*(o.highEnergy/t.q-(j.n+f.nE)) ≤
        o.terminalInfo - o.pilotLoss - (1-k.ε)/(v.p+k.θ)*o.hotLoss +
          k.lam*(v.g*j.T+j.EL) + K*o.covSq - k.c*o.highLoss ∧
      K*o.covSq ≤ k.C₁*(k.γ*√v.g*f.u + v.g^2*(j.eB+k.θ*f.B)) := by
  refine ⟨m.C, m.C_pos.le, ?_, hcov⟩
  rw [hc, hl]
  exact bound w

end Comparison

section Thresholds
open Sync

variable {ι : Type*} {l : Filter ι} {t P T d q u v : ι → ℝ} {T₀ : ℝ}

/-- Select the extra heat as the cube root of the largest original
noise variance. Both the added heat and the decoupling cost vanish. -/
def heat (κ : ℝ) := κ ^ ((3:ℝ)⁻¹)

theorem heat_tendsto {κ : ι → ℝ} (hk : Tendsto κ l (𝓝[>] 0)) :
    Tendsto (fun i => heat (κ i)) l (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨(hk.mono_right nhdsWithin_le_nhds).rpow_const_nhds_zero
    (by norm_num), ?_⟩
  filter_upwards [hk.eventually self_mem_nhdsWithin] with i hi using rpow_pos_of_pos hi _

theorem heat_cost (m : Margin b) {κ : ι → ℝ} (hk : Tendsto κ l (𝓝[>] 0)) :
    ∀ᶠ i in l, κ i / heat (κ i)^2 < m.c₀/8 := by
  have ht := heat_tendsto hk
  filter_upwards [(ht.mono_right nhdsWithin_le_nhds).eventually
    (gt_mem_nhds (div_pos m.hc (by norm_num : (0 : ℝ) < 8))),
    hk.eventually self_mem_nhdsWithin, ht.eventually self_mem_nhdsWithin] with i hi hk' hs
  have he : heat (κ i)^3 = κ i := by
    simpa [heat] using rpow_inv_natCast_pow (le_of_lt hk') (by decide : (3:ℕ) ≠ 0)
  rw [div_lt_iff₀ (pow_pos hs _)]
  exact he.symm.trans_lt (by rw [pow_succ', sq]; exact mul_lt_mul_of_pos_right hi (mul_pos hs hs))

theorem heated_tendsto {κ : ι → ℝ} (hk : Tendsto κ l (𝓝[>] 0)) (ht : Tendsto t l (𝓝[>] 0)) :
    Tendsto (fun i => t i + 2*heat (κ i)) l (𝓝[>] 0) := by
  have hs := heat_tendsto hk
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · simpa only [mul_zero,add_zero] using (ht.mono_right nhdsWithin_le_nhds).add
      ((hs.mono_right nhdsWithin_le_nhds).const_mul 2)
  · filter_upwards [ht.eventually self_mem_nhdsWithin, hs.eventually self_mem_nhdsWithin]
      with i hi hj using add_pos hi (mul_pos zero_lt_two hj)

/-- Excess of the two logarithmic speeds over the unperturbed high
speed, before adding the high-block bump. -/
def drift (P T a b v : ℝ) :=
  rate P T a b v * (1+h P T (Sync.s P T a b v))^2 + speed P T a b v -
    (1/(1+v)^2 + 1)

theorem drift_uniform {K : Set ℝ} (hc : IsCompact K) (hp : K ⊆ Ioi 0)
    (hP : Tendsto P l atTop) (hT : Tendsto T l (𝓝 T₀)) (ht : 0 < T₀)
    (hu : Tendsto u l (𝓝[>] 0)) (hv : Tendsto v l (𝓝[>] 0)) :
    TendstoUniformlyOn (fun i z => drift (P i) (T i) (u i) (v i) z) (fun _ => 0) l K := by
  rw [← tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hc,
    tendstoLocallyUniformlyOn_iff_forall_tendsto]
  intro z hz
  have hz' : 0 < z := hp hz
  have hi : Tendsto (@Prod.fst ι ℝ) (l ×ˢ 𝓝[K] z) l := tendsto_fst
  have hw : Tendsto (@Prod.snd ι ℝ) (l ×ˢ 𝓝[K] z) (𝓝 z) :=
    tendsto_snd.mono_right nhdsWithin_le_nhds
  have hs := s_tendsto (hP.comp hi) (hT.comp hi) ht (hu.comp hi) (hv.comp hi) hw hz'
  have hn := speed_tendsto (hP.comp hi) (hT.comp hi) ht (hu.comp hi) (hv.comp hi) hw hz'
  have hh := h_tendsto_zero (hP.comp hi) (hT.comp hi) ht (hs.eventually (lt_mem_nhds hz'))
  have hr := hn.div ((hs.const_add 1).pow 2) (by positivity)
  have he := ((hr.mul ((hh.const_add 1).pow 2)).add hn).sub
    ((tendsto_const_nhds.div ((hw.const_add 1).pow 2) (by positivity) (a := 1)).add_const 1)
  rw [add_zero,one_pow,mul_one,sub_self] at he
  exact tendsto_left_nhds_uniformity.comp he

/-- A fixed bound on the bump is available before the constants are
chosen. It does not depend on either reference power. -/
theorem exists_bump_bound {K : Set ℝ} (hc : IsCompact K) (hp : K ⊆ Ioi 0) :
    ∃ G : ℝ, 0 ≤ G ∧ ∀ z ∈ K, |bump (log z)| ≤ G := by
  have he : ContinuousOn (fun z => |bump (log z)|) K :=
    (bump_cont.comp_continuousOn (continuousOn_log.mono
      fun _ hz => (show (0:ℝ) < _ from hp hz).ne')).abs
  obtain ⟨G,hG⟩ := hc.bddAbove_image he
  exact ⟨max G 0, le_max_right _ _, fun z hz =>
    (hG (mem_image_of_mem _ hz)).trans (le_max_left _ _)⟩

/-- A common speed error bound works for either low clock and for all
finite reference powers sufficiently close to the limiting regime. -/
theorem speed_margin (m : Margin b) {K : Set ℝ} (hc : IsCompact K) (hp : K ⊆ Ioi 0)
    (hG : ∀ z ∈ K, |bump (log z)| ≤ b.G) :
    ∃ σ > 0, 4*b.F*σ^2 ≤ 1 ∧
      ∀ {P T u v : ι → ℝ} {T₀ : ℝ}, Tendsto P l atTop → Tendsto T l (𝓝 T₀) → 0 < T₀ →
      Tendsto u l (𝓝[>] 0) → Tendsto v l (𝓝[>] 0) →
      ∀ᶠ i in l, ∀ z ∈ K, |drift (P i) (T i) (u i) (v i) z - m.lam*bump (log z)| ≤ σ := by
  have h : ∀ᶠ y : ℝ in 𝓝 0, 4*b.F*(b.G*m.lam+y)^2 < 1 :=
    (show ContinuousAt (fun y => 4*b.F*(b.G*m.lam+y)^2) 0 by fun_prop).eventually_lt
      continuousAt_const (by simpa using m.absorb)
  obtain ⟨y,hy,hy'⟩ := ((show ∀ᶠ y : ℝ in 𝓝[>] 0, 0 < y from self_mem_nhdsWithin).and
    (h.filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨_, add_pos_of_nonneg_of_pos (mul_nonneg b.hG m.hlam.le) hy, hy'.le, ?_⟩
  intro P T u v T₀ hP hT ht hu hv
  have hh := Metric.tendstoUniformlyOn_iff.mp (drift_uniform hc hp hP hT ht hu hv) y hy
  filter_upwards [hh] with i hi z hz
  have H := hi z hz
  rw [dist_zero_left,Real.norm_eq_abs] at H
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_pos m.hlam]
  linarith only [H, mul_le_mul_of_nonneg_left (hG _ hz) m.hlam.le]

private theorem reference_margin {T : ℝ} (m : Margin b) (hT : 0 < T)
    (ht : 1/(exp 1*T) < (exp 1)⁻¹ + m.c₀/4)
    (hP : Tendsto P l atTop) (hu : Tendsto u l (𝓝[>] 0)) :
    ∀ᶠ i in l, 1/(p (P i) T (u i)+u i) < (exp 1)⁻¹ + m.c₀/4 := by
  have hr := (p_tendsto hP tendsto_const_nhds hT hu).add (hu.mono_right nhdsWithin_le_nhds)
  rw [add_zero] at hr
  exact (tendsto_const_nhds.div hr (mul_pos (exp_pos _) hT).ne').eventually (gt_mem_nhds ht)

include a in
/-- First choose the window, then fix T just below one. The two
references can diverge independently. The initial heats u and v can
include the extra smoothing from the decoupling step. -/
theorem thresholds (r₀ : ℝ) :
    ∃ r > r₀, 0 < r ∧ ∀ᶠ T : ℝ in 𝓝[<] 1, 0 < T ∧ T < 1 ∧
      ∀ {P Q u v d q : ι → ℝ}, Tendsto P l atTop → Tendsto Q l atTop →
      Tendsto u l (𝓝[>] 0) → Tendsto v l (𝓝[>] 0) →
      Tendsto d l (𝓝[>] 0) → Tendsto q l (𝓝 (exp 1)) →
      ∀ᶠ i in l, u i < T ∧ v i < T ∧
        1/(p (P i) T (u i)+u i) < (exp 1)⁻¹ + m.c₀/4 ∧
        1/(p (Q i) T (v i)+v i) < (exp 1)⁻¹ + m.c₀/4 ∧
        1 + m.ξ < (q i+d i)*exp (-q i/(q i+d i)+m.lam) ∧
        1-ε/4 < ∫ w in -r..r, pathGain (Q i) T (v i / p (Q i) T (v i)) (d i/q i) w := by
  obtain ⟨r, hr, hr', hw⟩ := gain_window (l := l) (div_pos a.hε (by norm_num : (0:ℝ)<4))
    (by linarith only [a.hε']) r₀
  refine ⟨r,hr,hr',?_⟩
  have hc : ContinuousAt (fun T => 1/(exp 1*T)) (1:ℝ) := by fun_prop (disch := positivity)
  have he : 1/(exp 1*1) < (exp 1)⁻¹ + m.c₀/4 := by
    rw [mul_one,one_div]
    exact lt_add_of_pos_right _ (div_pos m.hc (by norm_num))
  have hl : 1 - ε/4/2 < 1 := by linarith only [a.hε]
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (eventually_gt_nhds hl),
    nhdsWithin_le_nhds (hc.eventually_lt continuousAt_const he)] with T ht hT hbound
  have hT₀ : 0 < T := by linarith only [hT,a.hε']
  refine ⟨hT₀,ht,?_⟩
  intro P Q u v d q hP hQ hu hv hd hq
  have hd' := hd.mono_right nhdsWithin_le_nhds
  have hratio : Tendsto (fun i => d i / q i) l (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have ho := hd'.div hq (exp_ne_zero 1)
      rw [zero_div] at ho
      exact ho
    · filter_upwards [hd.eventually self_mem_nhdsWithin, hq.eventually (lt_mem_nhds (exp_pos _))]
        with i hi hj using div_pos hi hj
  exact ((hu.mono_right nhdsWithin_le_nhds).eventually (gt_mem_nhds hT₀)).and
    (((hv.mono_right nhdsWithin_le_nhds).eventually (gt_mem_nhds hT₀)).and
      ((reference_margin m hT₀ hbound hP hu).and
        ((reference_margin m hT₀ hbound hQ hv).and
          ((terminal_margin hd' hq m.hlam).and
            (hw hQ tendsto_const_nhds hT (start_tendsto hQ tendsto_const_nhds hT₀ hv) hratio)))))

end Thresholds

section Covariance
open Letters Letters.Entropy Finset SyncGradient
open scoped RealInnerProductSpace

variable {ι κ κ' E : Type*} [Fintype ι] [Fintype κ] [Fintype κ']
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (e : OrthonormalBasis κ ℝ E) (p : Law ι) (W : ι → E)

def cross (D : κ' → ι → ℝ) :=
  ∑ i, ∑ j, (∑ a, p.prob a * (D i a * ⟪e j, W a⟫))^2

def total (p : Law ι) (D : κ' → ι → ℝ) := ∑ i, ∑ a, p.prob a * (D i a)^2

/-- Subtracting the conditional mean may enlarge the cross covariance.
Its contribution is bounded by the energy lost in that subtraction.
Only orthogonality with the residual is used here. -/
theorem covariance (D μ : κ' → ι → ℝ) {K₀ : ℝ} (hK : 0 ≤ K₀)
    (hW : CovLe e p W univ K₀) (horth : ∀ i, ∑ a, p.prob a * ((D i a-μ i a)*μ i a) = 0) :
    cross e p W (D-μ) ≤ 2*cross e p W D + 2*K₀*(total p D - total p (D-μ)) := by
  have he : total p D - total p (D-μ) = total p μ := by
    unfold total
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    have hi := horth i
    apply sub_eq_zero.mp
    rw [← sum_sub_distrib, ← sum_sub_distrib]
    have h2 := congrArg (fun z : ℝ => 2*z) hi
    simp only [mul_sum, mul_zero] at h2
    refine Eq.trans (sum_congr rfl fun a _ => ?_) h2
    simp only [Pi.sub_apply]
    ring
  rw [he]
  have hc : cross e p W μ ≤ K₀*total p μ := by
    unfold cross total
    rw [mul_sum]
    exact sum_le_sum fun i _ => cov_row e p W hW hK (μ i)
  apply le_trans (b := 2*cross e p W D + 2*cross e p W μ) _ (by linarith only [hc])
  unfold cross
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  simp only [Pi.sub_apply, sub_mul, mul_sub, sum_sub_distrib]
  linarith only [sq_nonneg ((∑ a, p.prob a * (D i a * ⟪e j, W a⟫)) +
    (∑ a, p.prob a * (μ i a * ⟪e j, W a⟫)))]

end Covariance


section Projection
open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- On the fixed interval use the Hilbert space of square integrable
vectors. R is the innovation, Y the sum of the two residuals less the
noise, and P its projection onto the same observations as Q. -/
theorem pairing (R Y Q P : E) {V : ℝ} (hV : 0 ≤ V)
    (hη : ‖R‖^2 = x.η) (hY : ⟪R,Y⟫ = x.η) (hQ : ⟪R,Q⟫ = ⟪P,Q⟫)
    (hs : ‖Y-Q‖^2 ≤ V^2*x.M) (hp : ‖P‖^2 ≤ a.δ*(x.E+x.W))
    (hq : ‖Q‖^2 ≤ V^2*x.L₁) :
    x.η ≤ V * (√(x.η*x.M) + √(a.δ*(x.E+x.W)*x.L₁)) := by
  have h₁ : ⟪R,Y-Q⟫ ≤ V*√(x.η*x.M) := by
    refine (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans ?_)
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,mul_pow,hη,sq_sqrt (mul_nonneg x.hη x.M_nn)]
    linarith only [mul_le_mul_of_nonneg_left hs x.hη]
  have h₂ : ⟪P,Q⟫ ≤ V*√(a.δ*(x.E+x.W)*x.L₁) := by
    refine (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans ?_)
    apply le_of_sq_le_sq _ (by positivity)
    have h₃ := mul_nonneg a.hδ.le (add_nonneg x.hE x.hW)
    rw [mul_pow,mul_pow,sq_sqrt (mul_nonneg h₃ x.h₁)]
    linarith only [mul_le_mul hp hq (sq_nonneg _) h₃]
  rw [inner_sub_right,hY,hQ] at h₁
  linarith only [h₁,h₂]

/-- In the Hilbert space weighted by the low clock, Y is the score term
and Z is the projection of the separately normalized displacement.
The two allowances on the last line of the proof can be met by first
increasing the probe noise and then increasing the reference power. -/
theorem projected_gain (Y Z : E) {C : ℝ}
    (hL : ‖Y-Z‖^2 = x.L₁)
    (hscore : I/P * (H-C*(x.E+x.W)) ≤ ‖Y‖^2)
    (hprobe : ‖Z‖^2 ≤ a.δ'^2/2*(x.E+x.W))
    (href : (1-a.δ')*(I/P)*C ≤ a.δ'/2) :
    (1-a.δ')*H/P*I - a.δ'*(x.E+x.W) ≤ x.L₁ := by
  have hd : 0 < 1-a.δ' := by linarith only [a.hε',a.probe]
  have hy : (1-a.δ')*‖Y‖^2 - a.δ'/2*(x.E+x.W) ≤ ‖Y-Z‖^2 := by
    have hu := sq_nonneg ‖a.δ' • Y - Z‖
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      real_inner_smul_left] at hu
    rw [norm_sub_sq_real]
    apply le_of_mul_le_mul_left _ a.hδ'
    linarith only [hu,hprobe,mul_nonneg a.hδ'.le (sq_nonneg ‖Z‖)]
  have he := mul_le_mul_of_nonneg_right href (add_nonneg x.hE x.hW)
  have hs := mul_le_mul_of_nonneg_left hscore hd.le
  rw [hL] at hy
  simp only [div_eq_mul_inv] at he hs hy ⊢
  linarith only [he,hs,hy]

end Projection

/-- The reported initial entropy can be bounded by the limiting heated
estimate plus its decoupling cost. All other terms are evaluated after
positive Gaussian smoothing. Intermediate labels need not converge. -/
structure Approximation {b : Base} {m : Margin b} {ε : ℝ} (a : Accuracy m ε)
    (initial terminal P H D U W : ℝ) where
  startLimit : ℝ
  entry : ℕ → ℝ
  exit : ℕ → ℝ
  hot : ℕ → ℝ
  energy : ℕ → ℝ
  covSq : ℕ → ℝ
  marginal : ℕ → ℝ
  start_le : initial ≤ startLimit
  entry_limit : Tendsto entry atTop (𝓝 startLimit)
  exit_limit : Tendsto exit atTop (𝓝 terminal)
  hot_limit : Tendsto hot atTop (𝓝 H)
  energy_limit : Tendsto energy atTop (𝓝 D)
  cov_limit : Tendsto covSq atTop (𝓝 U)
  marginal_limit : Tendsto marginal atTop (𝓝 W)
  finite : ∀ᶠ n in atTop, Nonempty (Witness a (entry n) (exit n) P (hot n)
    (energy n) (covSq n) (marginal n))

/-- The constants survive independent finite approximations of the two
input laws. Only the endpoint statistics enter the limit. -/
theorem limit_bound {W : ℝ} (w : Approximation a initial terminal P H D U W) :
    initial ≤ terminal - (1-ε)/P*H + ((exp 1)⁻¹-m.c)*D + m.C*U - m.c*W := by
  have ht := (((w.exit_limit.sub (w.hot_limit.const_mul ((1-ε)/P))).add
    (w.energy_limit.const_mul ((exp 1)⁻¹-m.c))).add (w.cov_limit.const_mul m.C)).sub
    (w.marginal_limit.const_mul m.c)
  refine w.start_le.trans (le_of_tendsto_of_tendsto w.entry_limit ht ?_)
  filter_upwards [w.finite] with n hn
  obtain ⟨y⟩ := hn
  exact bound y

section ComparisonLimit
open Six.Comparison

/-- Component interface for the general-input version of the sync
field, after passage to the limit at fixed heats. -/
theorem comparison_limit (k : Constants) (v : Reference) (f : Frame)
    (j : Row) (t : Heats) (o : Observation) (a : Accuracy m k.ε)
    (hc : k.c = m.c) (hl : k.lam = (exp 1)⁻¹-m.c)
    (w : Approximation a
      (o.ψ - (j.n+f.nE)*log (t.q+t.d) - t.q/(t.q+t.d)*(o.highEnergy/t.q-(j.n+f.nE)))
      (o.terminalInfo-o.pilotLoss) (v.p+k.θ) o.hotLoss (v.g*j.T+j.EL) o.covSq o.highLoss)
    (hcov : m.C * o.covSq ≤ k.C₁*(k.γ*√v.g*f.u + v.g^2*(j.eB+k.θ*f.B))) :
    ∃ K ≥ 0,
      o.ψ - (j.n+f.nE)*log (t.q+t.d) - t.q/(t.q+t.d)*(o.highEnergy/t.q-(j.n+f.nE)) ≤
        o.terminalInfo - o.pilotLoss - (1-k.ε)/(v.p+k.θ)*o.hotLoss +
          k.lam*(v.g*j.T+j.EL) + K*o.covSq - k.c*o.highLoss ∧
      K*o.covSq ≤ k.C₁*(k.γ*√v.g*f.u + v.g^2*(j.eB+k.θ*f.B)) := by
  refine ⟨m.C, m.C_pos.le, ?_, hcov⟩
  rw [hc, hl]
  exact limit_bound w

end ComparisonLimit

/-- Quantitative choice of the hot probe variance β = r². The
disclosure scale K is already fixed. All inputs on the last line
are the marginal divergence, the conditional information, and the
conditional-mean bound from the separate noisy probe. -/
theorem probe {K c δ : ℝ} (hK : 0 ≤ K) (hc : 0 < c) (hδ : 0 < δ) :
    ∀ᶠ r : ℝ in atTop, ∀ E W div info pred : ℝ, 0 ≤ E → 0 ≤ W →
      div ≤ K*E/(2*r^2) →
      info ≤ 3/(1+c*r^2)*(E/2+W+E/r) →
      pred ≤ r*(div+info) → pred ≤ δ*(E+W) := by
  filter_upwards [eventually_ge_atTop (1:ℝ), eventually_ge_atTop ((K/2+6/c)/δ)]
    with r hr hs E W d i y hE hW hd hi hy
  have hp : 0 < r := zero_lt_one.trans_le hr
  have hed : E/r ≤ E := div_le_self hE hr
  have hu : i ≤ 3/(c*r^2)*(2*(E+W)) :=
    hi.trans (mul_le_mul (div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (by linarith)) (by linarith) (by positivity) (by positivity))
  have hl : d ≤ K*(E+W)/(2*r^2) := hd.trans
    (div_le_div_of_nonneg_right (by linarith only [mul_nonneg hK hW]) (by positivity))
  refine hy.trans ((mul_le_mul_of_nonneg_left (add_le_add hl hu) hp.le).trans ?_)
  rw [show r*(K*(E+W)/(2*r^2)+3/(c*r^2)*(2*(E+W))) = (K/2+6/c)/r*(E+W)
      by field_simp; ring]
  exact mul_le_mul_of_nonneg_right ((div_le_iff₀ hp).mpr
    (by linarith only [(div_le_iff₀ hδ).mp hs])) (add_nonneg hE hW)

section Signed
open Sync SyncSeparation

/-- Control the signed acceleration by the actual bump, the central
integrated estimation error, and the two terms left by posterior
orthogonality. Decomposing the block contribution ΓV into the total
and the two signed low-block terms is enough. -/
theorem signed_acceleration {r diff Γ ΓA ΓL xv : ℝ → ℝ} {M G N R : ℝ}
    (hG : 0 ≤ G) (hN : 0 ≤ N) (hR : G ≤ R) (hM : G*M ≤ R)
    (hχ : ∀ w ∈ central, bump w ≤ G)
    (hr : ∀ w ∈ central, 0 ≤ r w) (hd : ∀ w ∈ central, 0 ≤ diff w)
    (hg : ∀ w ∈ central, 0 ≤ Γ w)
    (hx : ∀ w ∈ central, xv w = r w + diff w - (Γ w - ΓA w - ΓL w))
    (hri : IntegrableOn r central)
    (hi : IntegrableOn (fun w => diff w + Γ w + |ΓA w| + |ΓL w|) central)
    (hcost : (∫ w in central, diff w + Γ w + |ΓA w| + |ΓL w|) ≤ M*N)
    (hxi : IntegrableOn (fun w => bump w * xv w) central) :
    |∫ w in central, bump w * xv w| ≤ R*((∫ w in central, r w) + N) := by
  have h : (∫ w in central, ‖bump w * xv w‖) ≤
      ∫ w in central, G * (r w + (diff w + Γ w + |ΓA w| + |ΓL w|)) := by
    refine setIntegral_mono_on hxi.norm (Integrable.const_mul (hri.fun_add hi) G) measurableSet_Icc ?_
    intro w hw
    rw [norm_eq_abs,abs_mul,abs_of_nonneg (bump_nonneg _),hx _ hw]
    apply mul_le_mul (hχ w hw) _ (abs_nonneg _) hG
    apply abs_le.mpr
    constructor <;> linarith only [hr _ hw,hd _ hw,hg _ hw,
      le_abs_self (ΓA w),neg_le_abs (ΓA w),le_abs_self (ΓL w),neg_le_abs (ΓL w)]
  rw [integral_const_mul, integral_add hri hi] at h
  rw [← norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans (h.trans ?_)
  have hnn : 0 ≤ ∫ w in central, r w := setIntegral_nonneg measurableSet_Icc hr
  linarith only [mul_le_mul_of_nonneg_left hcost hG,
    mul_le_mul_of_nonneg_right hR hnn, mul_le_mul_of_nonneg_right hM hN]

end Signed

/-- The order of choices in the three-block bound. The displacement
margin, covariance coefficient and terminal noise increment are fixed
before ε. In particular every sufficiently small positive ε also
meets the stricter payment constraint used in the receiver comparison. -/
theorem calibrated (b : Base) {cap : ℝ} (hcap : 0 < cap) :
    ∃ m : Margin b, m.lam < cap ∧ 0 < m.c ∧ 0 < m.C ∧ 0 < m.ξ ∧
      0 < (exp 1)⁻¹ - m.c ∧
      (∀ᶠ ε : ℝ in 𝓝[>] 0, ((exp 1)⁻¹-m.c)*exp 1 < 1-3*ε) ∧
      ∀ ε ∈ Ioo (0:ℝ) 1, ∃ a : Accuracy m ε,
        ∀ {initial terminal P H D U W : ℝ},
        Approximation a initial terminal P H D U W →
        initial ≤ terminal - (1-ε)/P*H + ((exp 1)⁻¹-m.c)*D + m.C*U - m.c*W := by
  obtain ⟨m,hm⟩ := choose_margin b hcap
  refine ⟨m,hm,m.c_pos,m.C_pos,m.ξ_pos,m.gap.1,?_,?_⟩
  · have he : 0 < (1-((exp 1)⁻¹-m.c)*exp 1)/3 := by linarith only [m.gap.2]
    filter_upwards [nhdsWithin_le_nhds (eventually_lt_nhds he)] with ε hε
    linarith only [hε]
  · intro ε hε
    exact ⟨choose_accuracy m hε.1 hε.2, fun w => limit_bound w⟩

end Six.SyncComplement
