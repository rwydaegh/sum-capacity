import Six.FineContinuation
import Six.EulerPath
import Six.AnglePrice
import Six.Payment
import Six.CutoffComparison

/-! Combination of the three output estimates. The logarithms and
moment corrections are kept separate from the divergences. This makes
the cancellation of the label costs independent of stationarity. -/

noncomputable section
namespace Six.Comparison
open Real PhasePrice Filter
open scoped Topology

/-- Fixed parameters of the estimates. The residual coefficient includes
the small variance factor. The other four K's are allowed to be large. -/
structure Constants where
  c : ℝ
  C₁ : ℝ
  γ : ℝ
  ν : ℝ
  θ : ℝ
  lam : ℝ
  ε : ℝ
  res : ℝ
  label : ℝ
  fine : ℝ
  low : ℝ
  weak : ℝ
  c_pos : 0 < c
  C₁_nonneg : 0 ≤ C₁
  γ_pos : 0 < γ
  ν_nonneg : 0 ≤ ν
  θ_nonneg : 0 ≤ θ
  θ_le : θ ≤ 1
  lam_nonneg : 0 ≤ lam
  ε_pos : 0 < ε
  gap : lam * exp 1 < 1 - 3*ε
  res_nonneg : 0 ≤ res
  label_nonneg : 0 ≤ label
  fine_nonneg : 0 ≤ fine
  low_nonneg : 0 ≤ low
  weak_nonneg : 0 ≤ weak

/-- The two prices have slopes β and α on the high and low coordinates. -/
structure Reference where
  g : ℝ
  β : ℝ
  α : ℝ
  h : ℝ
  z : ℝ
  r : ℝ
  s : ℝ
  t : ℝ
  p : ℝ

def Reference.a (v : Reference) := v.g * v.h
def Reference.w (v : Reference) := 1 - 2*v.a

structure Frame where
  nE : ℝ
  k₀ : ℝ
  u : ℝ
  B : ℝ
  hu : 0 ≤ u
  huE : u ≤ nE
  huL : u ≤ k₀
  hB : 0 ≤ B

/-- Quantities measured at one receiver or on its own input. D is the
joint divergence of the three high outputs. TD is the divergence of
the low block at the large terminal noise level. -/
structure Row where
  n : ℝ
  mom : AnglePrice.Moments
  Y : ℝ
  O : ℝ
  D : ℝ
  Dplus : ℝ
  Dstar : ℝ
  D₁ : ℝ
  G : ℝ
  J : ℝ
  R : ℝ
  bU : ℝ
  info : ℝ
  err : ℝ
  eB : ℝ
  TD : ℝ
  T : ℝ
  EL : ℝ
  hn : 0 ≤ n
  hD : 0 ≤ D
  hDstar : 0 ≤ Dstar
  hG : 0 ≤ G
  hJ : 0 ≤ J
  hR : 0 ≤ R
  heB : 0 ≤ eB
  hTD : 0 ≤ TD

variable (k : Constants) (v : Reference) (f : Frame) (i j : Row)

/-- The residual cost Q. -/
def residual := i.eB + j.eB + v.g * (i.Dstar + j.Dstar)

/-- The total against which we measure small errors. -/
def totalLoss :=
  residual v i j + v.g*f.B + (i.J+j.J) + (i.R+j.R) + (i.G+j.G)

def angular := k.C₁*k.γ*√v.g*f.u

def fullRef :=
  full i.n j.n f.nE f.k₀ (K0 v.g v.s v.t) (PhasePrice.H v.g v.s v.t)
    (Ls v.g v.z) (KL v.g v.p) + AnglePrice.full v.g v.s v.t v.z v.p i.mom j.mom

def secondRef :=
  second i.n j.n f.nE f.k₀ (P0 v.g v.s) v.g (C v.g v.s)
    (As v.g v.r) (KL v.g v.p) + AnglePrice.second v.g v.s v.r v.p i.mom j.mom

def mainRef :=
  main i.n j.n f.nE f.k₀ (K0 v.g v.s v.t) v.g (C v.g v.s)
    (Bs v.g v.z v.r) (KL v.g v.p) +
      AnglePrice.main v.g v.s v.t v.z v.r v.p i.mom j.mom

def cleanRef :=
  clean i.n f.nE f.k₀ (C v.g v.s) (Cs v.g v.r) (CL v.p) +
    AnglePrice.clean v.g v.s v.r v.p i.mom

def powerCharge :=
  charge i.n j.n f.nE f.k₀ v.β v.α v.g (P0 v.g v.s) v.t v.z v.p +
    AnglePrice.charge v.g v.β v.α i.mom

def weightedRef :=
  v.a*fullRef v f i j + v.a*secondRef v f i j + v.w*mainRef v f i j -
    cleanRef v f i - powerCharge v f i j

/-- The individual entropy bounds before averaging with the three
weights. In particular info has not been replaced by the charge bound. -/
structure Apart : Prop where
  full : i.Y ≤ fullRef v f i j - i.D
  second : i.Y ≤ secondRef v f i j - i.Dplus - j.Dplus - i.Dstar +
    i.info + j.bU + i.err
  clean : i.O = cleanRef v f i - i.Dplus + i.eB - i.D₁ + i.bU
  residual₁ : i.D₁ ≤ k.res*residual v i j
  err : v.a*i.err ≤ 2*v.a*k.θ*f.B + k.fine*√(√v.g)*
    ((i.J+residual v i j+i.R)+(j.J+residual v i j+j.R)+v.g*f.B)

structure OtherEstimates : Prop extends Apart k v f i j where
  charge : i.info ≤ i.bU + k.label*(i.J+residual v i j)

structure Estimates : Prop extends OtherEstimates k v f i j where
  main : i.Y ≤ mainRef v f i j + i.eB/(v.g*C v.g v.s) +
    i.bU - i.Dplus - (i.J+i.R)/2 - k.c*j.G + k.lam*(v.g*j.T+j.EL) -
    (1-2*k.ε)/v.p*i.TD + angular k v f + k.ν*(residual v i j + v.g*f.B)

/-- The part outside the reference price. The bU and Dplus terms
here are antisymmetric under exchange of the senders. -/
def remainder :=
  i.D₁ - v.a*i.Dstar - (1-v.w/(v.g*C v.g v.s))*i.eB - v.a*i.D +
  v.a*i.err + v.a*k.label*(i.J+residual v i j) +
  v.a*((j.bU-j.Dplus)-(i.bU-i.Dplus)) +
  v.w*(k.lam*(v.g*j.T+j.EL) - (1-2*k.ε)/v.p*i.TD -
    (i.J+i.R)/2 - k.c*j.G + angular k v f + k.ν*(residual v i j+v.g*f.B))

/-- The weights sum to one. The information paid for disclosing a
label at this receiver is paired with the clean observation. -/
theorem weighted (h : Estimates k v f i j) (ha : 0 ≤ v.a) (hw : 0 ≤ v.w) :
    i.Y - i.O - powerCharge v f i j ≤ weightedRef v f i j + remainder k v f i j := by
  have hf := mul_le_mul_of_nonneg_left h.full ha
  have hs := mul_le_mul_of_nonneg_left h.second ha
  have hm := mul_le_mul_of_nonneg_left h.main hw
  have hl := mul_le_mul_of_nonneg_left h.charge ha
  rw [h.clean]
  unfold weightedRef remainder
  unfold Reference.w at hm ⊢
  linear_combination hf + hs + hm + hl

def prices :=
  (i.n+j.n) * WS v.g v.β v.h v.s v.t + f.nE * WA v.g v.β v.h v.z v.r +
    f.k₀ * WL v.g v.α v.p

def rotation :=
  AnglePrice.delta v.g v.a (K0 v.g v.s v.t) (PhasePrice.H v.g v.s v.t) (C v.g v.s) *
    (i.mom.Δ+j.mom.Δ)

/-- The reference terms reduce to the three phase prices, plus one
term accounting for the difference between the two frames. -/
theorem reference_sum (hg : 0 < v.g) (hs : 0 < v.s) (ht : 0 ≤ v.t)
    (hz : 0 < v.z) (hr : 0 ≤ v.r) (hp : 0 ≤ v.p)
    (hstat : Stationary v.g v.β v.h v.z v.r v.s v.t)
    (hl : v.α*v.g*((1+v.g)*v.p+v.g)*(1+v.p)=1) :
    weightedRef v f i j + weightedRef v f j i = prices v f i j + rotation v i j := by
  have ha : v.a = v.g*v.h := rfl
  have h₁ := aggregate i.n j.n f.nE f.k₀ v.β v.α hg hs ht hz hr hp ha
  have h₂ := AnglePrice.cancellation hg ha hstat hl i.mom j.mom
  unfold weightedRef fullRef secondRef mainRef cleanRef powerCharge prices rotation Reference.w
  linear_combination h₁ + h₂

/-- Positive errors in the label and residual estimates. -/
def errors :=
  i.D₁ + v.a*i.err + v.a*k.label*(i.J+residual v i j)

/-- Losses other than the angular one and the joint output divergence. -/
def losses :=
  v.a*i.Dstar + (1-v.w/(v.g*C v.g v.s))*i.eB +
    v.w*((i.J+i.R)/2 + k.c*i.G)

/-- Net cost of both Gaussian replacements before using either transport bound. -/
def transfer :=
  k.lam*v.g*(i.T+j.T) + (k.lam*(i.EL+j.EL) - (1-2*k.ε)/v.p*(i.TD+j.TD))

theorem residual_symm : residual v j i = residual v i j := by unfold residual; ring

theorem total_symm : totalLoss v f j i = totalLoss v f i j := by unfold totalLoss residual; ring

theorem remainder_sum :
    remainder k v f i j + remainder k v f j i =
      (errors k v i j + errors k v j i) - (losses k v i + losses k v j) +
      (v.w*transfer k v i j - v.a*(i.D+j.D)) +
      2*v.w*(angular k v f + k.ν*(residual v i j+v.g*f.B)) := by
  unfold remainder errors losses transfer
  rw [residual_symm v i j]
  ring

theorem residual_nonneg (hg : 0 < v.g) : 0 ≤ residual v i j :=
  add_nonneg (add_nonneg i.heB j.heB) (mul_nonneg hg.le (add_nonneg i.hDstar j.hDstar))

theorem total_nonneg (hg : 0 < v.g) : 0 ≤ totalLoss v f i j := by
  unfold totalLoss
  have hQ := residual_nonneg v i j hg
  linarith only [hQ, mul_nonneg hg.le f.hB, i.hJ, j.hJ, i.hR, j.hR, i.hG, j.hG]

def η := min (1/100 : ℝ) (k.c/2)

def labelRate (g : ℝ) :=
  k.res + 6*k.θ + 2*k.fine*√(√g) + 3*g*k.label

/-- The extra charge for one label and the estimate with weight a.
The coefficient does not involve any of the dimensions. -/
theorem errors_le (hg : 0 < v.g) (ha' : v.a ≤ 3*v.g)
    (he : Estimates k v f i j) :
    errors k v i j ≤ labelRate k v.g * totalLoss v f i j := by
  have hQ := residual_nonneg v i j hg
  have hB := mul_nonneg hg.le f.hB
  have hQ' : residual v i j + i.J ≤ totalLoss v f i j := by
    unfold totalLoss
    linarith only [hB, j.hJ, j.hR, i.hR, i.hG, j.hG]
  have hB' : v.g*f.B ≤ totalLoss v f i j := by
    unfold totalLoss
    linarith only [hQ, j.hJ, i.hJ, j.hR, i.hR, i.hG, j.hG]
  have hm : (i.J+residual v i j+i.R)+(j.J+residual v i j+j.R)+v.g*f.B ≤
      2*totalLoss v f i j := by
    unfold totalLoss
    linarith only [hB, i.hJ, j.hJ, j.hR, i.hR, i.hG, j.hG]
  have ht := mul_le_mul_of_nonneg_right ha' (mul_nonneg k.θ_nonneg f.hB)
  have ht' := mul_le_mul_of_nonneg_left hB' k.θ_nonneg
  have hl := mul_le_mul_of_nonneg_right ha'
    (mul_nonneg k.label_nonneg (add_nonneg i.hJ hQ))
  have hl' := mul_le_mul_of_nonneg_left hQ' (mul_nonneg hg.le k.label_nonneg)
  have hd := mul_le_mul_of_nonneg_left (le_trans (le_add_of_nonneg_right i.hJ) hQ') k.res_nonneg
  have hf := mul_le_mul_of_nonneg_left hm (mul_nonneg k.fine_nonneg (sqrt_nonneg (√v.g)))
  unfold errors labelRate
  linarith only [hd, he.residual₁, ht, ht', hl, hl', hf, he.err]



theorem losses_le (hg : 0 < v.g) (hh : 1/100 ≤ v.h)
    (hw : 1/2 ≤ v.w) (hC : 1/100 ≤ 1 - v.w/(v.g*C v.g v.s)) :
    η k * totalLoss v f i j ≤ losses k v i + losses k v j + (1/100)*v.g*f.B := by
  have he : η k ≤ 1/100 := min_le_left _ _
  have hc : η k ≤ k.c/2 := min_le_right _ _
  have hjr : η k ≤ v.w/2 := by linarith
  have hg' : η k ≤ v.w*k.c := by
    linarith only [hc, mul_le_mul_of_nonneg_right hw k.c_pos.le]
  have h₁ := mul_le_mul_of_nonneg_right (he.trans hh)
    (mul_nonneg hg.le (add_nonneg i.hDstar j.hDstar))
  have h₂ := mul_le_mul_of_nonneg_right (he.trans hC) (add_nonneg i.heB j.heB)
  have h₃ := mul_le_mul_of_nonneg_right hjr
    (add_nonneg (add_nonneg i.hJ j.hJ) (add_nonneg i.hR j.hR))
  have h₄ := mul_le_mul_of_nonneg_right hg' (add_nonneg i.hG j.hG)
  have h₅ := mul_le_mul_of_nonneg_right he (mul_nonneg hg.le f.hB)
  unfold totalLoss residual losses Reference.a
  linear_combination h₁ + h₂ + h₃ + h₄ + h₅

/-- The two payment estimates, before their coefficients are compared
with the remaining losses. -/
structure Payments : Prop where
  low : k.lam*(i.EL+j.EL) - (1-2*k.ε)/v.p*(i.TD+j.TD) ≤
    -(k.ε/v.p)*(i.TD+j.TD) +
      6*k.lam*k.low*√v.g*((i.R+j.R)+residual v i j+v.g*f.B)
  weak : k.lam*v.g*(i.T+j.T) ≤ (1-k.ε)*v.a*(i.D+j.D) +
      4*k.lam*k.weak*v.g*((i.G+j.G)+residual v i j+v.g*f.B)

def transportRate (g : ℝ) :=
  6*k.lam*k.low*√g + 4*k.lam*k.weak*g

theorem transfer_le (hg : 0 < v.g) (hp : 0 < v.p) (ha : 0 ≤ v.a)
    (hw : 0 ≤ v.w) (hw' : v.w ≤ 1) (h : Payments k v f i j) :
    v.w*transfer k v i j - v.a*(i.D+j.D) ≤ transportRate k v.g * totalLoss v f i j := by
  have hL : (i.R+j.R)+residual v i j+v.g*f.B ≤ totalLoss v f i j := by
    unfold totalLoss
    linarith only [i.hJ, j.hJ, i.hG, j.hG]
  have hB : (i.G+j.G)+residual v i j+v.g*f.B ≤ totalLoss v f i j := by
    unfold totalLoss
    linarith only [i.hJ, j.hJ, i.hR, j.hR]
  have hL' := mul_le_mul_of_nonneg_left hL
    (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 6) k.lam_nonneg)
      k.low_nonneg) (sqrt_nonneg v.g))
  have hB' := mul_le_mul_of_nonneg_left hB
    (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) k.lam_nonneg)
      k.weak_nonneg) hg.le)
  have hD := mul_nonneg ha (add_nonneg i.hD j.hD)
  have hT := mul_nonneg (div_nonneg k.ε_pos.le hp.le) (add_nonneg i.hTD j.hTD)
  have hpay : transfer k v i j ≤ v.a*(i.D+j.D) + transportRate k v.g * totalLoss v f i j := by
    unfold transfer transportRate
    linarith only [hL', hB', h.weak, h.low, hT, mul_nonneg k.ε_pos.le hD]
  apply sub_le_iff_le_add.mpr
  rw [add_comm]
  exact (mul_le_mul_of_nonneg_left hpay hw).trans (mul_le_of_le_one_left
    (add_nonneg hD (mul_nonneg (by
      unfold transportRate
      have := k.low_nonneg
      have := k.weak_nonneg
      have := k.lam_nonneg
      positivity) (total_nonneg v f i j hg))) hw')

def angleRate (g : ℝ) := (1/(200*AnglePrice.cost))*g

/-- Divergence paid for at the terminal high observation bounds the
paired-plane loss. Data processing is stated separately at each end. -/
structure Geometry : Prop where
  nonneg : 0 ≤ i.mom.Δ
  loss : ∃ D, (f.B - D/AnglePrice.cost)/2 ≤ v.g*i.mom.Δ ∧ D ≤ i.G

theorem rotation_le {δ : ℝ} (hg : 0 < v.g) (hg' : v.g < 1/100)
    (hn : Near δ v.g v.β v.h v.z v.r v.s v.t) (hδ : δ ≤ 1/100)
    (hi : Geometry v f i) (hj : Geometry v f j) :
    rotation v i j ≤ -(1/100)*v.g*f.B + angleRate v.g * totalLoss v f i j := by
  obtain ⟨D₁,h₁,hD₁⟩ := hi.loss
  obtain ⟨D₂,h₂,hD₂⟩ := hj.loss
  have hd := AnglePrice.delta_bound hg hg' hn hδ (show v.a = v.g*v.h from rfl)
  apply (AnglePrice.angle hg hd hi.nonneg hj.nonneg h₁ h₂ hD₁ hD₂).trans
  apply add_le_add le_rfl
  have hc := AnglePrice.cost_pos
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold totalLoss
  linarith only [residual_nonneg v i j hg, mul_nonneg hg.le f.hB, i.hJ,j.hJ,i.hR,j.hR]


def errorRate (g : ℝ) :=
  2*labelRate k g + transportRate k g + angleRate g + 2*k.ν

/-- The order of choices matters. Only ν, the pilot noise and the
coefficient in the residual estimate need small upper bounds. The
other error coefficients are fixed before the gain tends to zero. -/
theorem error_eventually (hsmall : 2*k.res + 12*k.θ + 2*k.ν < η k) :
    ∀ᶠ g in 𝓝 (0 : ℝ), errorRate k g ≤ η k := by
  have hc : Continuous (errorRate k) := by
    unfold errorRate labelRate transportRate angleRate
    fun_prop
  have h₀ : errorRate k 0 < η k := by
    simp only [errorRate, labelRate, transportRate, angleRate, sqrt_zero, mul_zero,
      zero_mul, add_zero]
    linarith only [hsmall]
  exact ((hc.continuousAt (x := 0)).eventually (gt_mem_nhds h₀)).mono
    fun _ hu => le_of_lt hu

/-- The neighborhood and the private stationarity equation. -/
structure Valid (δ : ℝ) : Prop where
  hg : 0 < v.g
  hg' : v.g < 1/100
  hδ : δ ≤ 1/100
  near : Near δ v.g v.β v.h v.z v.r v.s v.t
  hp : 0 < v.p
  hlow : v.α*v.g*((1+v.g)*v.p+v.g)*(1+v.p)=1

variable {δ : ℝ}

theorem weight_bounds (h : Valid v δ) :
    1/100 ≤ v.h ∧ 0 ≤ v.a ∧ v.a ≤ 3*v.g ∧
    1/2 ≤ v.w ∧ v.w ≤ 1 ∧ 1/100 ≤ 1-v.w/(v.g*C v.g v.s) := by
  have hh : 1/100 ≤ v.h := by linarith only [h.hδ, h.near.h_lo]
  have hh' : v.h ≤ 3 := by linarith only [h.hδ, h.near.h_hi, exp_one_lt_three]
  have ha : 0 ≤ v.a := mul_nonneg h.hg.le (by linarith)
  have ha' : v.a ≤ 3*v.g := by
    rw [Reference.a, mul_comm v.g v.h]
    exact mul_le_mul_of_nonneg_right hh' h.hg.le
  have hw : 1/2 ≤ v.w := by unfold Reference.w; linarith only [h.hg', ha']
  have hw' : v.w ≤ 1 := sub_le_self _ (by positivity)
  have hs : 3/2 ≤ v.s := by
    linarith only [h.hδ, (abs_lt.mp h.near.s_close).1, exp_one_gt_two]
  have hc : 3/2 ≤ v.g*C v.g v.s := by
    rw [C, P0, mul_add, mul_one, mul_div_cancel₀ _ h.hg.ne']
    linarith only [h.hg,hs]
  refine ⟨hh,ha,ha',hw,hw',?_⟩
  have ht : v.w/(v.g*C v.g v.s) ≤ 2/3 :=
    (div_le_iff₀ (by linarith : 0 < v.g*C v.g v.s)).mpr (by linarith)
  linarith

theorem main_errors (hw : v.w ≤ 1) (hg : 0 < v.g) :
    2*v.w*(angular k v f + k.ν*(residual v i j+v.g*f.B)) ≤
      2*angular k v f + 2*k.ν*totalLoss v f i j := by
  have hn : 0 ≤ angular k v f :=
    mul_nonneg (mul_nonneg (mul_nonneg k.C₁_nonneg k.γ_pos.le) (sqrt_nonneg _)) f.hu
  have hl : residual v i j+v.g*f.B ≤ totalLoss v f i j := by
    unfold totalLoss
    linarith only [i.hJ,j.hJ,i.hR,j.hR,i.hG,j.hG]
  have hp := add_nonneg hn (mul_nonneg k.ν_nonneg
    (add_nonneg (residual_nonneg v i j hg) (mul_nonneg hg.le f.hB)))
  linarith only [mul_le_mul_of_nonneg_left hl k.ν_nonneg,mul_le_mul_of_nonneg_right hw hp]

/-- Add the angular term and absorb all residuals against the retained
losses. The only surviving error counts the changed planes. -/
theorem absorb (h : Valid v δ) (he : errorRate k v.g ≤ η k)
    (hi : Estimates k v f i j) (hj : Estimates k v f j i)
    (hgi : Geometry v f i) (hgj : Geometry v f j) (hpay : Payments k v f i j) :
    rotation v i j + (remainder k v f i j + remainder k v f j i) ≤ 2*angular k v f := by
  obtain ⟨hh,ha,ha',hw,hw',hC⟩ := weight_bounds v h
  have h₁ := errors_le k v f i j h.hg ha' hi
  have h₂ := errors_le k v f j i h.hg ha' hj
  rw [total_symm v f i j] at h₂
  have h₃ := losses_le k v f i j h.hg hh hw hC
  have h₄ := transfer_le k v f i j h.hg h.hp ha (by linarith) hw' hpay
  have h₅ := rotation_le v f i j h.hg h.hg' h.near h.hδ hgi hgj
  have h₆ := main_errors k v f i j hw' h.hg
  have h₇ := mul_le_mul_of_nonneg_right he (total_nonneg v f i j h.hg)
  unfold errorRate at h₇
  rw [remainder_sum]
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇]

/-- Mixed-price comparison for the two receivers. The last term is
twice the only angular error that need not vanish at a fixed gain. -/
theorem master (h : Valid v δ) (he : errorRate k v.g ≤ η k)
    (hi : Estimates k v f i j) (hj : Estimates k v f j i)
    (hgi : Geometry v f i) (hgj : Geometry v f j) (hpay : Payments k v f i j) :
    (i.Y - i.O - powerCharge v f i j) + (j.Y - j.O - powerCharge v f j i) ≤
      prices v f i j + 2*k.C₁*k.γ*√v.g*f.u := by
  obtain ⟨_,ha,_,hw,_,_⟩ := weight_bounds v h
  have hw₀ : 0 ≤ v.w := by linarith
  have h₁ := add_le_add (weighted k v f i j hi ha hw₀) (weighted k v f j i hj ha hw₀)
  have hs : 0 < v.s := by linarith only [h.hδ, (abs_lt.mp h.near.s_close).1, exp_one_gt_two]
  have hz : 0 < v.z := by linarith only [h.hδ, (abs_lt.mp h.near.z_close).1, exp_one_gt_two]
  have h₂ := reference_sum v f i j h.hg hs h.near.t_lo hz (by linarith [h.near.r_lo])
    h.hp.le h.near.stationary h.hlow
  have h₃ := absorb k v f i j h he hi hj hgi hgj hpay
  unfold angular at h₃
  linarith only [h₁,h₂,h₃]



/-- The two transport estimates for just one sender. The weak estimate
contains the cost of the other sender with a factor g². -/
structure Transport : Prop where
  low : i.EL ≤ v.g*(1+v.p)*(i.TD+k.low*(i.R+residual v i j+v.g*k.θ*f.B))
  weak : i.T ≤ (1+k.ε)*(v.s+v.g+v.t)*i.D +
    k.weak*(j.G+v.g*(residual v i j+f.B+j.D)+v.g^2*j.T)

theorem enlarge {d : ℝ} (hd : δ ≤ d) (h : Near δ v.g v.β v.h v.z v.r v.s v.t) :
    Near d v.g v.β v.h v.z v.r v.s v.t :=
  ⟨h.stationary, h.slope.trans_le hd, h.z_close.trans_le hd, h.s_close.trans_le hd,
    by linarith only [hd, h.h_lo], by linarith only [hd, h.h_hi],
    h.r_lo, h.r_hi, h.t_lo, h.t_hi⟩

/-- The small-gain neighborhood is independent of the two words.
Neither payment estimate is required as an input. -/
theorem payment_threshold :
    ∃ d > 0, ∀ {δ : ℝ} {v : Reference} {f : Frame} {i j : Row},
      δ ≤ d → v.g < d → Valid v δ → 1/4 ≤ v.α → v.β ≤ v.α →
      Transport k v f i j → Transport k v f j i → Payments k v f i j := by
  obtain ⟨d,hd,hpay⟩ := Payment.payments k.lam_nonneg k.ε_pos k.gap k.low_nonneg k.weak_nonneg
  refine ⟨d,hd,?_⟩
  intro δ v f i j hδ hg h hα hβα hi hj
  have hn := enlarge v hδ h.near
  have hl : (exp 1)⁻¹-d ≤ v.α := by
    linarith only [hβα,(abs_lt.mp hn.slope).1]
  obtain ⟨hL,hB⟩ := hpay h.hg hg hn hα hl h.hp h.hlow
  have hjL := hj.low
  have hjB := hj.weak
  rw [residual_symm v i j] at hjL hjB
  have hQ := residual_nonneg v i j h.hg
  have hsumL := Payment.sum_low hi.low hjL
  have hsumB := Payment.sum_weak hi.weak hjB
  exact ⟨hL k.θ_le (add_nonneg i.hTD j.hTD) (add_nonneg i.hR j.hR) hQ f.hB hsumL,
    hB (show v.a = v.g*v.h from rfl) (add_nonneg i.hD j.hD)
      (add_nonneg i.hG j.hG) hQ f.hB hsumB⟩

/-- Actual scaled energy of the first word outside the common low
block. The scaled excess on E is already included in pi. -/
def highEnergy :=
  v.g*(i.n*P0 v.g v.s + i.mom.p + j.n*v.t + i.mom.b) + f.nE*v.z + i.mom.pi

def lowEnergy := v.g*(f.k₀*v.p+i.mom.l)

theorem charge_eq :
    powerCharge v f i j = v.β*highEnergy v f i j + v.α*lowEnergy v f i := by
  unfold powerCharge charge AnglePrice.charge highEnergy lowEnergy
  ring

variable {n : ℕ} {a b : ℝ}

/-- The output and clean entropies and the energy belong to the same
word. No estimate on the sum of rates is included in these identities. -/
structure Readings (a : ℝ) (x y : Word n) : Prop where
  out : i.Y = (x.join y a).H v.g
  clean : i.O = x.H 1
  energy : v.g*x.energy = highEnergy v f i j + lowEnergy v f i

theorem split_price (x y : Word n)
    (hi : Readings v f i j a x y) (hj : Readings v f j i b y x) :
    Φ a b v.g v.α x y =
      (i.Y - i.O - powerCharge v f i j) + (j.Y - j.O - powerCharge v f j i) -
      (v.α-v.β)*(highEnergy v f i j+highEnergy v f j i) := by
  rw [Φ, raw, ← hi.out, ← hi.clean, ← hj.out, ← hj.clean, charge_eq, charge_eq]
  linear_combination -v.α * hi.energy - v.α * hj.energy

/-- The remaining data for a pair of finite words consist of the frame,
the row identities and the separate information and transport estimates. -/
structure OtherBounds (a b : ℝ) (x y : Word n) : Prop where
  dim : i.n + j.n + f.nE + f.k₀ = n
  high : (i.n + j.n + f.nE)/4 ≤ highEnergy v f i j + highEnergy v f j i
  readings_i : Readings v f i j a x y
  readings_j : Readings v f j i b y x
  transport_i : Transport k v f i j
  transport_j : Transport k v f j i
  angle_i : Geometry v f i
  angle_j : Geometry v f j

structure Bounds (a b : ℝ) (x y : Word n) : Prop extends OtherBounds k v f i j a b x y where
  upper_i : Estimates k v f i j
  upper_j : Estimates k v f j i

/-- Uniform local hypotheses for the individual estimates on words
whose scaled sum covariance is at most eight times the identity. -/
def Inputs (δ g : ℝ) : Prop :=
  ∀ {a b β α h z r s t p : ℝ}, a^2 = g → b^2 = g → Near δ g β h z r s t →
    β ≤ α → α ≤ 10 → 0 < p → α*g*((1+g)*p+g)*(1+p)=1 →
    ∀ n : ℕ, 0 < n → ∀ x y : Word n, Capped g 8 x y →
      ∃ (f : Frame) (i j : Row), Bounds k ⟨g,β,α,h,z,r,s,t,p⟩ f i j a b x y


/-- Transfer the scalar calculation back to the original words. The
subtraction uses the actual high energy, including its excess moments. -/
theorem four_bound {x y : Word n} (h : Valid v δ) (he : errorRate k v.g ≤ η k)
    (hγ : 2*k.C₁*k.γ ≤ 1/16) (hxy : Bounds k v f i j a b x y)
    (hpay : Payments k v f i j) :
    Φ a b v.g v.α x y ≤ prices v f i j + f.u*(√v.g/16) -
      (v.α-v.β)*(highEnergy v f i j + highEnergy v f j i) := by
  rw [split_price v f i j x y hxy.readings_i hxy.readings_j]
  refine sub_le_sub ?_ le_rfl
  have hi := master k v f i j h he hxy.upper_i hxy.upper_j hxy.angle_i hxy.angle_j hpay
  linarith only [hi, mul_le_mul_of_nonneg_right hγ (mul_nonneg (sqrt_nonneg v.g) f.hu)]

/-- A zero private power cannot solve the private stationarity equation
at a bounded slope in this neighborhood. -/
theorem positive_private {p g α : ℝ} (hg : 0 < g) (hg' : g < 1/100)
    (hα : α ≤ 10) (hp : 0 ≤ p) (hstat : α*g*((1+g)*p+g)*(1+p)=1) : 0 < p := by
  rcases hp.eq_or_lt with he | hp
  · subst p
    have hu := mul_le_mul_of_nonneg_right hα (sq_nonneg g)
    have hv := mul_lt_mul_of_pos_left hg' hg
    linarith only [hu,hv,hg',hstat]
  · exact hp

/-- All rates, dimensions and constants in the entropy and transport
estimates may be asymmetric. The comparison uses the common covariance
cutoff only to invoke the individual estimates. -/
theorem joins_master (hγ : 2*k.C₁*k.γ ≤ 1/16)
    (hsmall : 2*k.res + 12*k.θ + 2*k.ν < η k) (hδ : 0 < δ)
    (hin : ∀ᶠ g in 𝓝[>] (0:ℝ), Inputs k δ g) :
    Joins.Master := by
  obtain ⟨d,hd,hpay⟩ := payment_threshold k
  let δ₀ := min (1/200:ℝ) (min d δ)
  have h₀ : 0 < δ₀ := by unfold δ₀; positivity
  have h₁ : δ₀ ≤ d := (min_le_right _ _).trans (min_le_left _ _)
  have h₂ : δ₀ ≤ δ := (min_le_right _ _).trans (min_le_right _ _)
  have h₃ : δ₀ < 1/100 :=
    (min_le_left _ _).trans_lt (by norm_num : (1:ℝ)/200 < 1/100)
  refine ⟨δ₀,h₀,h₃,?_⟩
  have he := (error_eventually k hsmall).filter_mono
    (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  filter_upwards [hin, he, self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds h₀)] with g hi herr hg hg'
  change 0 < g at hg
  change g < δ₀ at hg'
  refine Joins.CappedComparison.comparison ?_ h₃ hg
  intro a b β α h z r s t p ha hb hn hβα hα hp hlow n hn' x y hc
  let v : Reference := ⟨g,β,α,h,z,r,s,t,p⟩
  have hp' := positive_private hg (hg'.trans h₃) hα hp hlow
  have hv : Valid v δ₀ := ⟨hg,hg'.trans h₃,h₃.le,hn,hp',hlow⟩
  obtain ⟨f,i,j,hxy⟩ := hi ha hb (enlarge v h₂ hn) hβα hα hp' hlow n hn' x y hc
  have pay := hpay h₁ (hg'.trans_le h₁) hv ((Joins.slope_range h₃ hn).1.trans hβα)
    hβα hxy.transport_i hxy.transport_j
  exact ⟨i.n+j.n, f.nE, f.k₀, f.u, highEnergy v f i j + highEnergy v f j i,
    hxy.dim, add_nonneg i.hn j.hn, f.hu, f.huE, f.huL, hxy.high,
    four_bound k v f i j hv herr hγ hxy pay⟩


section Entrance

/-- If the Gaussian reference is enlarged from C−d to C, the change in
the inverse-variance term only helps. No upper bound on the conditional
second moment is needed. -/
theorem reference_change {g C d s X : ℝ} (hC : 0 < C) (hg : g^2 ≤ 1/2)
    (hs : 0 ≤ s) (hs' : s ≤ 1) (hd : 0 ≤ d) (hd' : d ≤ g^2*s*C) (hx : 0 ≤ X) :
    (log C + X/C) - (log (C-d) + X/(C-d)) ≤ 2*g^2*s := by
  have hh : d ≤ C/2 := by
    have hu := mul_le_mul_of_nonneg_right
      ((mul_le_of_le_one_right (sq_nonneg g) hs').trans hg) hC.le
    linarith only [hd',hu]
  have hw : 0 < C-d := by linarith
  have hi := div_le_div_of_nonneg_left hx hw (sub_le_self C hd)
  have hl := log_le_sub_one_of_pos (div_pos hC hw)
  rw [log_div hC.ne' hw.ne'] at hl
  have hq : C/(C-d) ≤ 1 + 2*g^2*s := by
    apply (div_le_iff₀ hw).mpr
    linarith only [hd',mul_le_mul_of_nonneg_left hh (mul_nonneg (sq_nonneg g) hs)]
  linarith only [hi,hl,hq]

/-- Summing over the eigenaxes gives twice g² times the sum of the
squared sines. The two sides can refer to conditional divergences since
their entropy terms are identical. -/
theorem reference_sum_le {ι : Type} [Fintype ι] {g P C : ℝ}
    (hP : 0 < P) (hC : P ≤ C) (hg : g^2 ≤ 1/2)
    (s X : ι → ℝ) (hs : ∀ l, 0 ≤ s l) (hs' : ∀ l, s l ≤ 1) (hx : ∀ l, 0 ≤ X l) :
    (∑ l, ((log C + X l/C) -
      (log (C-g^2*P*s l) + X l/(C-g^2*P*s l)))) ≤ 2*g^2*∑ l, s l := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro l _
  have hs₀ := hs l
  exact reference_change (hP.trans_le hC) hg hs₀ (hs' l) (by positivity)
    (by rw [mul_right_comm]; exact mul_le_mul_of_nonneg_left hC (by positivity)) (hx l)

/-- Uniform lower bound on the low power, using the upper bound on
the actual slope. In particular this estimate is valid when the two
slopes differ. -/
theorem low_large {p g α N : ℝ} (hN : 0 < N) (hg : 0 < g) (hg' : g ≤ 1)
    (hs : g < (10*((1+1)*N+1)*(1+N))⁻¹) (hp : 0 ≤ p) (hα : α ≤ 10)
    (hl : α*g*((1+g)*p+g)*(1+p)=1) : N ≤ p := by
  by_contra! h
  have hx : (1+g)*p+g ≤ (1+1)*N+1 := by
    exact add_le_add (mul_le_mul (by linarith) h.le hp (by norm_num)) hg'
  have hu : 10*g*((1+g)*p+g)*(1+p) ≤ 10*g*((1+1)*N+1)*(1+N) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hx (by positivity)) (by linarith)
      (by positivity) (by positivity)
  have ht := mul_le_mul_of_nonneg_right hα
    (show 0 ≤ g*((1+g)*p+g)*(1+p) by positivity)
  rw [← one_div,lt_div_iff₀ (by positivity)] at hs
  linarith only [hs,hl,ht,hu]

/-- Undoing the low-block heat change leaves a positive margin
between the nominal and final loss coefficients. -/
theorem terminal_low {p ε θ T D : ℝ} (hp : 0 < p) (he : 0 < ε) (he' : ε ≤ 1)
    (ht : 0 ≤ θ) (ht' : θ ≤ 1) (hlarge : ε⁻¹ ≤ p) (hD : 0 ≤ D) (hTD : D ≤ T) :
    (1-2*ε)/p*D ≤ (1-ε)/(p+θ)*T := by
  have hs : 1 ≤ p*ε := by rwa [← one_div,div_le_iff₀ he] at hlarge
  have ha : (1-2*ε)/p ≤ (1-ε)/(p+θ) := by
    rw [div_le_div_iff₀ hp (by positivity)]
    linarith only [ht',hs,mul_nonneg he.le ht]
  exact mul_le_mul ha hTD hD (div_nonneg (sub_nonneg.mpr he') (by positivity))

end Entrance


section Scaling

/-- Fixed choices for the three-block comparison. ξ is measured after
undoing the scale changes and ξend before undoing them. -/
structure Heats where
  ξ : ℝ
  ξend : ℝ
  η₀ : ℝ
  H : ℝ
  D : ℝ
  ξ_pos : 0 < ξ
  ξ_lt : ξ < 1
  η_pos : 0 < η₀
  η_le : η₀ ≤ 1/10
  noise : 1 + 4*ξ ≤ (1+ξend)*(1-2*η₀)
  H_pos : 0 < H
  D_ge : 8*H+1 ≤ D

variable (b : Heats)
def Heats.ell (b : Heats) := 1-2*b.η₀
def Heats.d (b : Heats) := exp 1*b.η₀
def Heats.q (b : Heats) := exp 1*(1-b.η₀)

/-- Reciprocal squared scale applied to one row of the entrance
observation. B is its total variance, M the interference variance. -/
def Heats.scale (b : Heats) (B M : ℝ) := b.ell*B^2/(M*exp 1)
def Heats.highNoise (b : Heats) := (b.d + 1.6*b.q)/(exp 1*b.ell)

theorem Heats.q_pos : 0 < b.q :=
  mul_pos (exp_pos _) (by linarith only [b.η_le])

theorem Heats.qd : b.q + b.d = exp 1 := by unfold Heats.q Heats.d; ring

theorem Heats.ell_pos : 0 < b.ell := by unfold Heats.ell; linarith only [b.η_le]

theorem Heats.highNoise_le : b.highNoise ≤ 2 := by
  apply (div_le_iff₀ (mul_pos (exp_pos 1) b.ell_pos)).mpr
  unfold Heats.d Heats.q Heats.ell
  linarith only [mul_le_mul_of_nonneg_left b.η_le (exp_pos 1).le, exp_pos 1]

theorem Heats.scale_bounds {B M : ℝ} (hB : exp 1 - b.ξ/4 ≤ B)
    (hu : B ≤ 4) (hM : 1 ≤ M) (hMB : M ≤ B) :
    1+3*b.ξ ≤ (1+b.ξend)*b.scale B M ∧ b.H ≤ b.D / b.scale B M := by
  have hm : 0 < M := by linarith
  have hb : 0 < B := hm.trans_le hMB
  have hel := b.ell_pos
  have hscale : 0 < b.scale B M := by unfold Heats.scale; positivity
  have hnum : b.ell*B^2 ≤ 16 := by
    have hl : b.ell ≤ 1 := by unfold Heats.ell; linarith only [b.η_pos]
    linarith only [mul_le_mul_of_nonneg_right hl (sq_nonneg B),
      pow_le_pow_left₀ hb.le hu 2]
  have hupper : b.scale B M ≤ 8 := by
    apply (div_le_iff₀ (by positivity : 0 < M*exp 1)).mpr
    linarith only [hnum, mul_le_mul_of_nonneg_right hM (exp_pos 1).le, exp_one_gt_two]
  refine ⟨?_, (le_div_iff₀ hscale).mpr (by
    linarith only [b.D_ge,mul_le_mul_of_nonneg_left hupper b.H_pos.le])⟩
  rw [Heats.scale, ← mul_div_assoc, le_div_iff₀ (by positivity)]
  have he : 1+4*b.ξ ≤ (1+b.ξend)*b.ell := b.noise
  have hξ := b.ξ_pos
  have h₁ : (1+3*b.ξ)*exp 1 ≤ (1+4*b.ξ)*B := by
    linarith only [mul_le_mul_of_nonneg_left hB (show 0 ≤ 1+4*b.ξ by positivity),
      mul_le_mul_of_nonneg_left b.ξ_lt.le hξ.le,
      mul_le_mul_of_nonneg_left exp_one_gt_two.le hξ.le,hξ]
  linarith only [mul_le_mul_of_nonneg_left hMB
    (show 0 ≤ (1+3*b.ξ)*exp 1 by positivity),
    mul_le_mul_of_nonneg_right h₁ hb.le, mul_le_mul_of_nonneg_right he (sq_nonneg B)]

def scaleB := b.scale (v.g*C v.g v.s) (v.g*(P0 v.g v.s + k.θ))
def scaleE := b.scale (Bs v.g v.z v.r) (v.z-v.g^2*v.r)

theorem scales (h : Valid v δ) (hd : δ ≤ b.ξ/4) :
    (1+3*b.ξ ≤ (1+b.ξend)*scaleB k v b ∧ b.H ≤ b.D/scaleB k v b) ∧
    (1+3*b.ξ ≤ (1+b.ξend)*scaleE v b ∧ b.H ≤ b.D/scaleE v b) := by
  have hg := h.hg
  have hg' := h.hg'
  have hδ := h.hδ
  obtain ⟨hs,hs'⟩ := abs_lt.mp h.near.s_close
  obtain ⟨hz,hz'⟩ := abs_lt.mp h.near.z_close
  have hr : 0 ≤ v.r := by linarith only [h.near.r_lo]
  have hr' := h.near.r_hi
  have hx := mul_nonneg hg.le hr
  have hx' := mul_le_mul_of_nonneg_left hr' hg.le
  constructor
  · unfold scaleB C P0
    rw [mul_add,mul_one,mul_div_cancel₀ _ hg.ne',mul_add,mul_div_cancel₀ _ hg.ne']
    apply b.scale_bounds
    · linarith
    · linarith [exp_one_lt_three]
    · linarith [exp_one_gt_two,mul_nonneg hg.le k.θ_nonneg]
    · linarith [mul_le_mul_of_nonneg_left k.θ_le hg.le]
  · unfold scaleE Bs
    apply b.scale_bounds
    · linarith
    · linarith [exp_one_lt_three]
    · linarith only [hz,hδ,exp_one_gt_two,hg',
        mul_le_mul_of_nonneg_left hr' (sq_nonneg v.g), mul_lt_mul_of_pos_right hg' hg]
    · linarith [mul_nonneg (sq_nonneg v.g) hr]

end Scaling


section MainEstimate

variable (b : Heats)

/-- Two conditional divergences use different references for the same
heated observation. The vectors list the squared sines and the second
moments in the eigenbasis of the reference. -/
structure Observation where
  dim : ℕ
  sineSq : Fin dim → ℝ
  moment : Fin dim → ℝ
  κ : ℝ
  ψ₀ : ℝ
  ψ : ℝ
  highEnergy : ℝ
  covSq : ℝ
  terminalInfo : ℝ
  meanInfo : ℝ
  shiftedInfo : ℝ
  shiftedLoss : ℝ
  sideInfo : ℝ
  pilotLoss : ℝ
  hotLoss : ℝ
  highLoss : ℝ

variable (o : Observation)

def heatedRef := P0 v.g v.s + k.θ + o.κ

def referenceError :=
  let B := heatedRef k v o
  ∑ l, ((log B + o.moment l/B) -
    (log (B-v.g^2*P0 v.g v.s*o.sineSq l) + o.moment l/(B-v.g^2*P0 v.g v.s*o.sineSq l)))

/-- Separate inputs from the entrance argument, the three-block
comparison, the covariance estimate and conditional information.
The noise-order hypotheses are verified below at the actual scales. -/
structure SyncFacts : Prop where
  heat : o.ψ₀ ≤ o.ψ + referenceError k v o
  κ_nonneg : 0 ≤ o.κ
  sine_nonneg : ∀ l, 0 ≤ o.sineSq l
  sine_le : ∀ l, o.sineSq l ≤ 1
  sine_sum : ∑ l, o.sineSq l = f.B
  moment_nonneg : ∀ l, 0 ≤ o.moment l
  sync : ∃ K ≥ 0,
    o.ψ - (j.n+f.nE)*log (b.q+b.d) - b.q/(b.q+b.d)*(o.highEnergy/b.q-(j.n+f.nE)) ≤
      o.terminalInfo - o.pilotLoss - (1-k.ε)/(v.p+k.θ)*o.hotLoss +
        k.lam*(v.g*j.T+j.EL) + K*o.covSq - k.c*o.highLoss ∧
    K*o.covSq ≤ k.C₁*(k.γ*√v.g*f.u + v.g^2*(j.eB+k.θ*f.B))
  high_degrade : b.highNoise ≤ 2 → j.G ≤ o.highLoss
  hot_degrade : b.H ≤ b.D-k.θ → b.H ≤ b.D → b.H ≤ b.D/scaleB k v b →
    b.H ≤ b.D/scaleE v b → i.TD ≤ o.hotLoss
  terminal_degrade : 1+3*b.ξ ≤ (1+b.ξend)*scaleB k v b →
    1+3*b.ξ ≤ (1+b.ξend)*scaleE v b → o.terminalInfo ≤ o.meanInfo
  coupling : v.g*v.r ≤ b.ξ → ∃ U, o.meanInfo ≤ U ∧
    FineInformation.Continuation o.shiftedInfo U b.ξ
      ((v.g*v.r+(1+b.ξ))*o.shiftedLoss)
  shifted_nonneg : 0 ≤ o.shiftedLoss
  shifted_le : o.shiftedLoss ≤ i.D₁
  label_degrade : o.shiftedInfo ≤ i.bU - i.J
  chain : o.shiftedInfo ≤ i.bU - o.sideInfo
  pilot_degrade : i.Dplus ≤ o.pilotLoss
  pilot_drop : i.R = o.pilotLoss - i.Dplus + o.sideInfo

structure EntranceFacts : Prop extends SyncFacts k v f i j b o where
  entrance : i.Y ≤ mainRef v f i j + i.eB/(v.g*C v.g v.s) +
    o.ψ₀ - (j.n+f.nE)*log (exp 1) - (o.highEnergy-(j.n+f.nE)*b.q)/exp 1 +
    k.ν/3*(residual v i j + v.g*f.B)

theorem scalar_reference (h : Valid v δ) (hf : EntranceFacts k v f i j b o) :
    o.ψ₀ ≤ o.ψ + 2*v.g^2*f.B := by
  have hs : 0 < v.s := by linarith only [h.hδ, (abs_lt.mp h.near.s_close).1, exp_one_gt_two]
  have hp : 0 < P0 v.g v.s := div_pos hs h.hg
  have hc : P0 v.g v.s ≤ heatedRef k v o := by
    unfold heatedRef
    linarith only [k.θ_nonneg,hf.κ_nonneg]
  have hg : v.g^2 ≤ 1/2 := by
    linarith only [mul_lt_mul_of_pos_right h.hg' h.hg,h.hg']
  have he := reference_sum_le hp hc hg o.sineSq o.moment
    hf.sine_nonneg hf.sine_le hf.moment_nonneg
  rw [hf.sine_sum] at he
  exact hf.heat.trans (add_le_add le_rfl he)

/-- Average the two information bounds. One half retains the loss J
and the other half retains the conditional pilot divergence drop R. -/
theorem means (h : Valid v δ) (hd : δ ≤ b.ξ/4) (hx : v.g*v.r ≤ b.ξ)
    (hf : EntranceFacts k v f i j b o) (hD : i.D₁ ≤ k.res*residual v i j)
    (hr : 3/b.ξ*k.res ≤ k.ν/3) :
    o.terminalInfo - o.pilotLoss ≤ i.bU - i.Dplus - (i.J+i.R)/2 +
      k.ν/3*residual v i j := by
  obtain ⟨hB,hE⟩ := scales k v b h hd
  have ht := hf.terminal_degrade hB.1 hE.1
  have hξ := b.ξ_pos
  have h₁ : (v.g*v.r+(1+b.ξ))/b.ξ ≤ 3/b.ξ :=
    div_le_div_of_nonneg_right (by linarith only [hx,b.ξ_lt]) hξ.le
  have h₂ := mul_le_mul h₁ (hf.shifted_le.trans hD) hf.shifted_nonneg (by positivity)
  have h₃ := mul_le_mul_of_nonneg_right hr (residual_nonneg v i j h.hg)
  obtain ⟨U,hU,hc⟩ := hf.coupling hx
  have hm := hU.trans (FineInformation.mean hc b.ξ_pos)
  rw [← div_mul_eq_mul_div] at hm
  linarith only [h₂,h₃,ht,hm,hf.label_degrade,hf.chain,hf.pilot_degrade,hf.pilot_drop]

theorem normalized_mass :
    b.q/(b.q+b.d)*(o.highEnergy/b.q-(j.n+f.nE)) =
      (o.highEnergy-(j.n+f.nE)*b.q)/exp 1 := by
  rw [b.qd]
  have hq := b.q_pos
  field_simp

end MainEstimate


section Assemble

variable (b : Heats) (o : Observation)

/-- The change of Gaussian reference and the nonangular part of the
covariance correction cost at most one third of the entrance allowance. -/
theorem reference_and_covariance (h : Valid v δ) (hg : (2+k.C₁)*v.g ≤ k.ν/3) :
    2*v.g^2*f.B + k.C₁*(k.γ*√v.g*f.u + v.g^2*(j.eB+k.θ*f.B)) ≤
      angular k v f + k.ν/3*(residual v i j+v.g*f.B) := by
  have hQ : j.eB ≤ residual v i j := by
    unfold residual
    linarith only [i.heB,mul_nonneg h.hg.le (add_nonneg i.hDstar j.hDstar)]
  have he : v.g*(j.eB+k.θ*f.B) ≤ residual v i j + v.g*f.B := by
    linarith only [hQ,mul_le_mul_of_nonneg_right (show v.g ≤ 1 by linarith [h.hg']) j.heB,
      mul_le_mul_of_nonneg_right k.θ_le (mul_nonneg h.hg.le f.hB)]
  have hb := mul_le_mul_of_nonneg_left he (mul_nonneg k.C₁_nonneg h.hg.le)
  have hc := residual_nonneg v i j h.hg
  have hd := mul_le_mul_of_nonneg_right hg (add_nonneg hc (mul_nonneg h.hg.le f.hB))
  unfold angular
  linarith only [hb,hd,mul_nonneg h.hg.le hc]

/-- Recover the estimate of weight 1−2a. Neither the final information
bound nor the coefficient in front of TD is a premise. -/
theorem main_estimate (h : Valid v δ) (hd : δ ≤ b.ξ/4)
    (hx : v.g*v.r ≤ b.ξ) (hp : k.ε⁻¹ ≤ v.p)
    (hg : (2+k.C₁)*v.g ≤ k.ν/3) (hr : 3/b.ξ*k.res ≤ k.ν/3)
    (he : OtherEstimates k v f i j) (hf : EntranceFacts k v f i j b o) :
    Estimates k v f i j := by
  refine ⟨he,?_⟩
  have h₁ := scalar_reference k v f i j b o h hf
  have h₂ := means k v f i j b o h hd hx hf he.residual₁ hr
  have h₃ := reference_and_covariance k v f i j h hg
  have h₄ := mul_le_mul_of_nonneg_left (hf.high_degrade b.highNoise_le) k.c_pos.le
  obtain ⟨hB,hE⟩ := scales k v b h hd
  have ht := hf.hot_degrade (by linarith only [b.H_pos,b.D_ge,k.θ_le])
    (by linarith only [b.H_pos,b.D_ge]) hB.2 hE.2
  have hε : k.ε ≤ 1 := by
    linarith only [k.gap,mul_nonneg k.lam_nonneg (exp_pos 1).le]
  have h₅ := terminal_low h.hp k.ε_pos hε k.θ_nonneg k.θ_le hp i.hTD ht
  obtain ⟨K,_,hs,hc⟩ := hf.sync
  rw [normalized_mass,b.qd] at hs
  have hu := mul_nonneg k.ν_nonneg (mul_nonneg h.hg.le f.hB)
  linarith only [hf.entrance,hs,hc,h₁,h₂,h₃,h₄,h₅,hu]

/-- All input hypotheses for one output before using the three-block
comparison. The two observations need not have the same dimension. -/
structure RawBounds (a₁ a₂ : ℝ) (x y : Word n) : Prop
    extends OtherBounds k v f i j a₁ a₂ x y where
  other_i : OtherEstimates k v f i j
  other_j : OtherEstimates k v f j i
  entrance_i : ∃ obs, EntranceFacts k v f i j b obs
  entrance_j : ∃ obs, EntranceFacts k v f j i b obs

def RawInputs (δ g : ℝ) : Prop :=
  ∀ {a₁ a₂ β α h z r s t p : ℝ}, a₁^2 = g → a₂^2 = g → Near δ g β h z r s t →
    β ≤ α → α ≤ 10 → 0 < p → α*g*((1+g)*p+g)*(1+p)=1 →
    ∀ n : ℕ, 0 < n → ∀ x y : Word n, Capped g 8 x y →
      ∃ (f : Frame) (i j : Row), RawBounds k ⟨g,β,α,h,z,r,s,t,p⟩ f i j b a₁ a₂ x y

end Assemble


/-- The extra smallness needed to convert the terminal estimates into
the row with weight 1−2a can be imposed uniformly over all powers,
words and both cross signs. -/
theorem of_entrance (b : Heats) (hν : 0 < k.ν) (hr : 3/b.ξ*k.res ≤ k.ν/3)
    (hδ : 0 < δ) (hin : ∀ᶠ g in 𝓝[>] (0:ℝ), RawInputs k b δ g) :
    ∃ d > 0, ∀ᶠ g in 𝓝[>] (0:ℝ), Inputs k d g := by
  let d := min δ (min (b.ξ/4) (1/100))
  have hd : 0 < d := by
    have := b.ξ_pos
    unfold d
    positivity
  have hdδ : d ≤ δ := min_le_left _ _
  have hdξ : d ≤ b.ξ/4 := (min_le_right _ _).trans (min_le_left _ _)
  have hdg : d ≤ 1/100 := (min_le_right _ _).trans (min_le_right _ _)
  let N := k.ε⁻¹
  have hN : 0 < N := inv_pos.mpr k.ε_pos
  have hP : 0 < (10*((1+1)*N+1)*(1+N))⁻¹ := by positivity
  have hC : 0 < 2+k.C₁ := by linarith only [k.C₁_nonneg]
  have hρ : 0 < k.ν/3/(2+k.C₁) := by positivity
  refine ⟨d,hd,?_⟩
  filter_upwards [hin, self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hd),
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hP),
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hρ)] with g hi hg hgd hgp hgr
  change 0 < g at hg
  change g < d at hgd
  have hg' := hgd.trans_le hdg
  have hu : (2+k.C₁)*g ≤ k.ν/3 := by
    rw [mul_comm]
    exact (lt_div_iff₀ hC).mp hgr |>.le
  intro a₁ a₂ β α h z r s t p ha hb hn hβα hα hp hl n hn' x y hc
  let v : Reference := ⟨g,β,α,h,z,r,s,t,p⟩
  have hv : Valid v d := ⟨hg,hg',hdg,hn,hp,hl⟩
  have hx : g*r ≤ b.ξ := by
    linarith only [mul_le_mul_of_nonneg_left hn.r_hi hg.le,hgd,hdξ,hg]
  have hp' := low_large hN hg (by linarith only [hg']) hgp hp.le hα hl
  obtain ⟨f,i,j,hxy⟩ := hi ha hb (enlarge v hdδ hn) hβα hα hp hl n hn' x y hc
  obtain ⟨o,ho⟩ := hxy.entrance_i
  obtain ⟨o',ho'⟩ := hxy.entrance_j
  exact ⟨f,i,j,hxy.toOtherBounds,main_estimate k v f i j b o hv hdξ hx hp' hu hr hxy.other_i ho,
    main_estimate k v f j i b o' hv hdξ hx hp' hu hr hxy.other_j ho'⟩


namespace TwoRows

/-! The two blocks in the change of amplitude are B and E. Use false
for the first block and true for the second. -/

variable (b : Heats)

def base (l : Bool) :=
  if l then Bs v.g v.z v.r else v.g*C v.g v.s

def interference (l : Bool) :=
  if l then v.z-v.g^2*v.r else v.g*(P0 v.g v.s+k.θ)

def noise (l : Bool) :=
  if l then As v.g v.r else v.g*(1-k.θ)

def speed (l : Bool) :=
  (1-b.ell*base v l/interference k v l)/(2*b.η₀)

def amplitude (l : Bool) := EulerPath.beta (speed k v b l) b.ell

def length (l : Bool) := if l then f.nE else j.n

def signalExcess (l : Bool) :=
  if l then j.mom.pi - v.g*j.mom.e else v.g*j.mom.p

def noiseExcess (l : Bool) :=
  if l then i.mom.e + v.g*j.mom.e else i.eB

theorem references (h : Valid v δ) (l : Bool) :
    1 ≤ interference k v l ∧ 0 ≤ noise k v l ∧ noise k v l ≤ 5*v.g ∧
    base v l = interference k v l + noise k v l := by
  have hg := h.hg
  have hg' := h.hg'
  have hr : 0 ≤ v.r := by linarith only [h.near.r_lo]
  have hgr := mul_le_mul_of_nonneg_left h.near.r_hi hg.le
  have hm := mul_le_mul_of_nonneg_left hgr hg.le
  have hsq := mul_lt_mul_of_pos_left hg' hg
  cases l
  · simp only [base, interference, noise, Bool.false_eq_true, ite_false, C, P0]
    rw [mul_add,mul_div_cancel₀ _ hg.ne',mul_add,mul_one,mul_div_cancel₀ _ hg.ne']
    refine ⟨?_,mul_nonneg hg.le (sub_nonneg.mpr k.θ_le),?_,by ring⟩
    · linarith only [h.hδ,(abs_lt.mp h.near.s_close).1,exp_one_gt_two,
        mul_nonneg hg.le k.θ_nonneg]
    · linarith only [hg, mul_nonneg hg.le k.θ_nonneg]
  · simp only [base, interference, noise, ite_true, As, Cs, Bs]
    refine ⟨?_,by positivity,?_,by ring⟩
    · linarith only [h.hδ,(abs_lt.mp h.near.z_close).1,exp_one_gt_two,hm,hsq,hg']
    · linarith only [hm,hsq,hgr,hg]

theorem amplitude_eq (l : Bool) :
    amplitude k v b l = b.ell * base v l / interference k v l := by
  have he := b.η_pos
  unfold amplitude speed EulerPath.beta
  rw [show 1-b.ell = 2*b.η₀ by unfold Heats.ell; ring, div_mul_cancel₀ _ (by positivity)]
  ring

theorem amplitudes (h : Valid v δ) (l : Bool) :
    0 < base v l ∧ 0 < amplitude k v b l ∧
    amplitude k v b l * interference k v l = b.ell * base v l := by
  obtain ⟨hM,hA,_,hB⟩ := references k v h l
  have hm : 0 < interference k v l := by linarith
  have hb : 0 < base v l := by linarith
  rw [amplitude_eq, div_mul_cancel₀ _ hm.ne']
  exact ⟨hb, div_pos (mul_pos b.ell_pos hb) hm, rfl⟩

theorem speeds (h : Valid v δ) (hg : 5*v.g ≤ b.η₀) (l : Bool) :
    1/2 ≤ speed k v b l ∧ speed k v b l ≤ 2 := by
  obtain ⟨hM,hA,hA',hB⟩ := references k v h l
  have hm : 0 < interference k v l := by linarith
  have he := b.η_pos
  have hl := b.ell_pos
  have H : b.ell * base v l / interference k v l ≤ 1 - b.η₀ := by
    apply (div_le_iff₀ hm).mpr
    rw [hB, Heats.ell]
    linarith only [hA',hg,mul_nonneg he.le hA,mul_le_mul_of_nonneg_left hM he.le]
  have H' : b.ell ≤ b.ell * base v l / interference k v l := by
    apply (le_div_iff₀ hm).mpr
    exact mul_le_mul_of_nonneg_left (by linarith only [hA,hB]) hl.le
  unfold speed
  constructor
  · exact (le_div_iff₀ (by positivity)).mpr (by linarith only [H])
  · unfold Heats.ell at H' ⊢
    exact (div_le_iff₀ (by positivity)).mpr (by linarith only [H',he])

/-- The same absolute constant works in both rows and for every
dimension, because A/B ≤ 5g. -/
theorem path {E E' : ℝ} {F Fstar : ℝ → ℝ} (h : Valid v δ) (hg : 5*v.g ≤ b.η₀)
    (hη : b.η₀ ≤ 1/32) (he : 0 ≤ E) (he' : 0 ≤ E')
    (hd : EulerPath.Data (base v) (noise k v) (speed k v b) v.g b.η₀ E E' F Fstar) :
    F 1 ≤ Fstar b.ell + 3136*((v.g+b.η₀)*v.g*E + E') := by
  have hbase (l : Bool) : 0 < base v l := (amplitudes k v b h l).1
  have ha (l : Bool) : 0 ≤ noise k v l := (references k v h l).2.1
  have ha' (l : Bool) : noise k v l ≤ 5*v.g*base v l := by
    obtain ⟨hM,hA,hA',hB⟩ := references k v h l
    exact hA'.trans (le_mul_of_one_le_right (mul_nonneg (by norm_num) h.hg.le)
      (by linarith only [hB,hA,hM]))
  have hp := EulerPath.path hbase ha ha' (fun l => (speeds k v b h hg l).1)
    (fun l => (speeds k v b h hg l).2) (by norm_num) h.hg (by linarith only [hg,h.hg])
    hη (by linarith only [hg,hη]) he he' hd
  norm_num only [show (64:ℝ)*(5+2)^2=3136 by norm_num] at hp
  exact hp

end TwoRows



namespace TwoRows

variable (b : Heats)

def kept :=
  i.n*log (K0 v.g v.s v.t) + (i.mom.pp + v.g*j.mom.b)/K0 v.g v.s v.t +
    f.k₀*log (KL v.g v.p) + (i.mom.l + v.g*j.mom.l)/KL v.g v.p

def initialCorrection (l : Bool) :=
  length f j l * log (base v l) + (noiseExcess v i j l + signalExcess v j l)/base v l

def terminalCorrection (l : Bool) :=
  length f j l * log (base v l * amplitude k v b l) +
    amplitude k v b l * signalExcess v j l / base v l

def entropyShift (l : Bool) :=
  length f j l * log (exp 1/(base v l * amplitude k v b l))

def terminalEnergy (l : Bool) :=
  exp 1 * amplitude k v b l / base v l *
    (length f j l * interference k v l + signalExcess v j l) + length f j l * b.d

theorem initial_terms (hg : 0 < v.g) :
    kept v f i j + initialCorrection v f i j false + initialCorrection v f i j true =
      mainRef v f i j + i.eB/(v.g*C v.g v.s) := by
  have hc : v.g*j.mom.p / (v.g*C v.g v.s) = j.mom.p / C v.g v.s :=
    mul_div_mul_left _ _ hg.ne'
  simp only [kept,initialCorrection,mainRef,PhasePrice.main,AnglePrice.main,
    length,base,noiseExcess,signalExcess,Bool.false_eq_true,ite_true,ite_false]
  linear_combination hc

theorem terminal_terms (h : Valid v δ) (l : Bool) :
    terminalCorrection k v f j b l + entropyShift k v f j b l =
      length f j l * log (exp 1) +
        (terminalEnergy k v f j b l - length f j l*b.q) / exp 1 := by
  obtain ⟨hb,ha,hm⟩ := amplitudes k v b h l
  have hd : exp 1*b.ell + b.d = b.q := by
    unfold Heats.ell Heats.d Heats.q
    ring
  unfold terminalCorrection entropyShift terminalEnergy
  rw [log_div (exp_pos 1).ne' (mul_pos hb ha).ne',← hd]
  field_simp
  linear_combination -(exp 1 * length f j l)*hm

/-- Conditions at the two ends of the path for the corrected entropy
with the same marginal divergence of the kept observation subtracted
throughout. -/
structure Endpoints (o : Observation) (F Fstar : ℝ → ℝ) : Prop where
  start : ∃ ψ, i.Y ≤ kept v f i j + ψ ∧
    F 1 = ψ - initialCorrection v f i j false - initialCorrection v f i j true
  stop : ∃ ψ, Fstar b.ell =
      ψ - terminalCorrection k v f j b false - terminalCorrection k v f j b true ∧
    o.ψ₀ = ψ + entropyShift k v f j b false + entropyShift k v f j b true
  energy : o.highEnergy = terminalEnergy k v f j b false + terminalEnergy k v f j b true

theorem evaluate {o : Observation} {F Fstar : ℝ → ℝ} (h : Valid v δ)
    (he : Endpoints k v f i j b o F Fstar) {E : ℝ}
    (hpath : F 1 ≤ Fstar b.ell + E) :
    i.Y ≤ mainRef v f i j + i.eB/(v.g*C v.g v.s) +
      o.ψ₀ - (j.n+f.nE)*log (exp 1) - (o.highEnergy-(j.n+f.nE)*b.q)/exp 1 + E := by
  obtain ⟨ψ,h₁,h₂⟩ := he.start
  obtain ⟨ψ',h₃,h₄⟩ := he.stop
  have hb := terminal_terms k v f j b h false
  have hE := terminal_terms k v f j b h true
  simp only [length,Bool.false_eq_true,ite_true,ite_false] at hb hE
  rw [he.energy,h₄,← initial_terms v f i j h.hg]
  rw [h₂,h₃] at hpath
  linear_combination h₁ + hpath - hb - hE

end TwoRows


namespace TwoRows

/-- Constants in the delayed divergence estimate. The constant warm
bounds divergence at the fixed smoothing variance r. The constant late
can depend on the previously fixed width of the amplitude path. -/
structure Smoothing (b : Heats) where
  warm : ℝ
  late : ℝ
  warm_nonneg : 0 ≤ warm
  late_nonneg : 0 ≤ late
  pilot_small : k.θ ≤ 1/2
  pilot_pos : 0 < k.θ
  width : b.η₀ ≤ 1/32
  time : 3136*(2*b.η₀ + 2*k.res) < k.ν/3
  angle : 3136*(1+late)*2*k.θ ≤ k.ν/3

def initialLoss := i.Dstar + i.eB/(v.g*(1-k.θ))
def disclosure := (k.θ⁻¹ + 2)*j.eB + 2*k.θ*f.B

variable (b : Heats) (m : Smoothing k b)

def lateLoss :=
  k.res*v.g*initialLoss k v i +
    m.late*v.g*(m.warm*residual v i j + disclosure k f j)

def drift (g : ℝ) :=
  3136*(2*(g+b.η₀+k.res) + (1+m.late)*g*(k.θ⁻¹+2) + m.late*g*m.warm)

theorem drift_eventually :
    ∀ᶠ g in 𝓝 (0 : ℝ), drift k b m g ≤ k.ν/3 := by
  have hc : Continuous (drift k b m) := by
    unfold drift
    fun_prop
  have h₀ : drift k b m 0 < k.ν/3 := by
    simp only [drift,zero_add,mul_zero,zero_mul,add_zero]
    linarith only [m.time]
  exact ((hc.continuousAt (x := 0)).eventually (gt_mem_nhds h₀)).mono
    fun _ hu => le_of_lt hu

include m in
theorem initial_bound (hg : 0 < v.g) :
    0 ≤ initialLoss k v i ∧ v.g*initialLoss k v i ≤ 2*residual v i j := by
  have ht : 0 < 1-k.θ := by linarith only [m.pilot_small]
  unfold initialLoss residual
  refine ⟨add_nonneg i.hDstar (div_nonneg i.heB (mul_pos hg ht).le),?_⟩
  have he : v.g * (i.eB/(v.g*(1-k.θ))) ≤ 2*i.eB := by
    rw [← mul_div_assoc, div_le_iff₀ (mul_pos hg ht)]
    linarith only [mul_le_mul_of_nonneg_right m.pilot_small (mul_nonneg hg.le i.heB)]
  linarith only [he,j.heB,mul_nonneg hg.le i.hDstar,mul_nonneg hg.le j.hDstar]

theorem disclosure_nonneg : 0 ≤ disclosure k f j :=
  add_nonneg (mul_nonneg (add_nonneg (inv_nonneg.mpr k.θ_nonneg) zero_le_two) j.heB)
    (mul_nonneg (mul_nonneg zero_le_two k.θ_nonneg) f.hB)

theorem late_nonneg (hg : 0 < v.g) : 0 ≤ lateLoss k v f i j b m :=
  add_nonneg (mul_nonneg (mul_nonneg k.res_nonneg hg.le)
    (initial_bound k v i j b m hg).1) (mul_nonneg (mul_nonneg m.late_nonneg hg.le)
      (add_nonneg (mul_nonneg m.warm_nonneg (residual_nonneg v i j hg))
        (disclosure_nonneg k f j)))

theorem path_error (h : Valid v δ) (hd : drift k b m v.g ≤ k.ν/3) :
    3136*((v.g+b.η₀)*v.g*(initialLoss k v i+disclosure k f j)+lateLoss k v f i j b m) ≤
      k.ν/3*(residual v i j+v.g*f.B) := by
  have hQ := residual_nonneg v i j h.hg
  have h₁ := mul_le_mul_of_nonneg_left (initial_bound k v i j b m h.hg).2
    (add_nonneg (add_nonneg h.hg.le b.η_pos.le) k.res_nonneg)
  have h₂ := mul_le_mul_of_nonneg_right
    (show v.g+b.η₀+m.late ≤ 1+m.late by linarith only [h.hg',m.width])
    (mul_nonneg h.hg.le (disclosure_nonneg k f j))
  have hj : j.eB ≤ residual v i j := by
    unfold residual
    linarith only [i.heB,mul_nonneg h.hg.le (add_nonneg i.hDstar j.hDstar)]
  have h₃ := mul_le_mul_of_nonneg_left hj
    (mul_nonneg (mul_nonneg (add_nonneg zero_le_one m.late_nonneg) h.hg.le)
      (add_nonneg (inv_nonneg.mpr k.θ_nonneg) zero_le_two))
  have h₄ := mul_le_mul_of_nonneg_right hd hQ
  have h₅ := mul_le_mul_of_nonneg_right m.angle (mul_nonneg h.hg.le f.hB)
  unfold drift at h₄
  unfold lateLoss disclosure
  unfold disclosure at h₂
  linear_combination 3136*h₁ + 3136*h₂ + 3136*h₃ + h₄ + h₅

end TwoRows


namespace TwoRows

variable (b : Heats) (m : Smoothing k b)

/-- A pair of entropy paths with the moment identities at the two
ends. The divergence bounds use the earlier and later residual costs
separately. No comparison of the two endpoint entropies is assumed. -/
structure PathWitness (o : Observation) where
  F : ℝ → ℝ
  Fstar : ℝ → ℝ
  ends : Endpoints k v f i j b o F Fstar
  flow : EulerPath.Data (base v) (noise k v) (speed k v b) v.g b.η₀
    (initialLoss k v i + disclosure k f j) (lateLoss k v f i j b m) F Fstar

/-- At these gains the full two-row path gives the entrance bound
with the first third of the error allowance. -/
theorem entrance {o : Observation} (h : Valid v δ) (hg : 5*v.g ≤ b.η₀)
    (hd : drift k b m v.g ≤ k.ν/3) (hs : SyncFacts k v f i j b o)
    (hw : PathWitness k v f i j b m o) : EntranceFacts k v f i j b o := by
  have he := add_nonneg (initial_bound k v i j b m h.hg).1 (disclosure_nonneg k f j)
  have he' := late_nonneg k v f i j b m h.hg
  have ht := path k v b h hg m.width he he' hw.flow
  exact ⟨hs,(evaluate k v f i j b h hw.ends ht).trans
    (add_le_add le_rfl (path_error k v f i j b m h hd))⟩

/-- Component estimates on the frame and on the two paths. -/
structure WordBounds (a₁ a₂ : ℝ) (x y : Word n) : Prop
    extends OtherBounds k v f i j a₁ a₂ x y where
  other_i : OtherEstimates k v f i j
  other_j : OtherEstimates k v f j i
  path_i : ∃ obs, SyncFacts k v f i j b obs ∧ Nonempty (PathWitness k v f i j b m obs)
  path_j : ∃ obs, SyncFacts k v f j i b obs ∧ Nonempty (PathWitness k v f j i b m obs)

def Components (δ g : ℝ) : Prop :=
  ∀ {a₁ a₂ β α h z r s t p : ℝ}, a₁^2 = g → a₂^2 = g → Near δ g β h z r s t →
    β ≤ α → α ≤ 10 → 0 < p → α*g*((1+g)*p+g)*(1+p)=1 →
    ∀ n : ℕ, 0 < n → ∀ x y : Word n, Capped g 8 x y →
      ∃ (f : Frame) (i j : Row), WordBounds k ⟨g,β,α,h,z,r,s,t,p⟩ f i j b m a₁ a₂ x y

theorem raw_inputs (hδ : 0 < δ)
    (hin : ∀ᶠ g in 𝓝[>] (0:ℝ), Components k b m δ g) :
    ∃ d > 0, ∀ᶠ g in 𝓝[>] (0:ℝ), RawInputs k b d g := by
  let d := min δ (1/100)
  have hd : 0 < d := lt_min hδ (by norm_num)
  have h₀ : 0 < b.η₀/5 := div_pos b.η_pos (by norm_num)
  have he := (drift_eventually k b m).filter_mono
    (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  refine ⟨d,hd,?_⟩
  filter_upwards [hin, he, self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hd),
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds h₀)] with g hi herr hg hgd hgw
  change 0 < g at hg
  change g < d at hgd
  change g < b.η₀/5 at hgw
  have hg' : 5*g ≤ b.η₀ := by linarith only [hgw]
  intro a₁ a₂ β α h z r s t p ha hb hn hβα hα hp hl n hn' x y hc
  let v : Reference := ⟨g,β,α,h,z,r,s,t,p⟩
  have ht : d ≤ 1/100 := min_le_right _ _
  have hv : Valid v d := ⟨hg,hgd.trans_le ht,ht,hn,hp,hl⟩
  obtain ⟨f,i,j,hxy⟩ := hi ha hb (enlarge v (min_le_left _ _) hn) hβα hα hp hl n hn' x y hc
  obtain ⟨o,ho,⟨hw⟩⟩ := hxy.path_i
  obtain ⟨o',ho',⟨hw'⟩⟩ := hxy.path_j
  exact ⟨f,i,j,hxy.toOtherBounds,hxy.other_i,hxy.other_j,
    ⟨o,entrance k v f i j b m hv hg' herr ho hw⟩,
    ⟨o',entrance k v f j i b m hv hg' herr ho' hw'⟩⟩

/-- All the local thresholds are chosen before the gain. This is the
bridge from the two individual differential estimates and the
three-block comparison to the mixed-price argument. -/
theorem inputs (hr : 3/b.ξ*k.res ≤ k.ν/3) (hδ : 0 < δ)
    (hin : ∀ᶠ g in 𝓝[>] (0:ℝ), Components k b m δ g) :
    ∃ d > 0, ∀ᶠ g in 𝓝[>] (0:ℝ), Inputs k d g := by
  obtain ⟨d,hd,hi⟩ := raw_inputs k b m hδ hin
  have hν : 0 < k.ν := by linarith only [m.time,b.η_pos,k.res_nonneg]
  exact of_entrance k b hν hr hd hi

end TwoRows

end Six.Comparison
