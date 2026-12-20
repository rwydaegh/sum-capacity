import Six.FrameClean

/-!
# Choosing the scales before the words

The terminal comparison fixes its gap and its final noise variances first.
The constants for residual decay may depend on the heat r. The coefficients
in terms that vanish with the gain can depend on all preceding choices.
-/

noncomputable section
namespace Six.FrameParameters

open Real Filter Comparison Comparison.TwoRows
open scoped Topology

/-- Inputs supplied by the terminal comparison and the finite-heat bounds.
The last function can majorize all three error constants. -/
structure Data where
  c : ℝ
  C₁ : ℝ
  endNoise : ℝ
  H : ℝ
  T : ℝ
  ηmax : ℝ
  rmax : ℝ → ℝ
  pair : ℝ → ℝ
  late : ℝ → ℝ → ℝ
  error : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ
  hc : 0 < c
  hc' : c < (exp 1)⁻¹
  hC : 0 ≤ C₁
  hend : 0 < endNoise
  hH : 0 < H
  hT : T < 1
  hη : 0 < ηmax
  hr : ∀ u, 0 < u → 0 < rmax u

theorem small_mul {a b : ℝ} (K : ℝ) (ha : 0 < a) (hb : 0 < b) :
    ∃ t : ℝ, 0 < t ∧ t < a ∧ K * t < b := by
  have hc : Continuous (fun t : ℝ => K*t) := by fun_prop
  have he : ∀ᶠ t : ℝ in 𝓝 0, K*t < b :=
    (hc.continuousAt (x := 0)).eventually (gt_mem_nhds (by simpa using hb))
  have hs : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ t < a ∧ K*t < b := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ha),
      he.filter_mono nhdsWithin_le_nhds] with t ht ht' ht''
    exact ⟨ht, ht', ht''⟩
  exact hs.exists

variable (p : Data)

def Data.price (d : Data) := (exp 1)⁻¹ - d.c

theorem price_gap :
    0 < p.price ∧ 0 < p.c*exp 1/4 ∧ p.price*exp 1 < 1-3*(p.c*exp 1/4) := by
  refine ⟨sub_pos.mpr p.hc', div_pos (mul_pos p.hc (exp_pos _)) (by norm_num), ?_⟩
  rw [Data.price, sub_mul, inv_mul_cancel₀ (exp_pos 1).ne']
  linarith only [mul_pos p.hc (exp_pos 1)]

theorem heats {ν : ℝ} (hν : 0 < ν) :
    ∃ b : Heats, b.ξend = p.endNoise ∧ b.H = p.H ∧
      b.η₀ < p.ηmax ∧ b.η₀ ≤ 1/32 ∧ 3136 * (2*b.η₀) < ν/6 := by
  obtain ⟨ξ, hx, hx', he⟩ := small_mul 4 one_pos p.hend
  obtain ⟨u, hu, hu', hu''⟩ := small_mul (2*(1+p.endNoise))
    (show 0 < min p.ηmax (min (1/32) (ν/40000)) from
      lt_min p.hη (lt_min (by norm_num) (by positivity))) (sub_pos.mpr he)
  obtain ⟨hu₁, hu₂⟩ := lt_min_iff.mp hu'
  obtain ⟨hu₃, hu₄⟩ := lt_min_iff.mp hu₂
  have hne : 1 + 4*ξ ≤ (1+p.endNoise)*(1-2*u) := by linarith only [hu'']
  exact ⟨⟨ξ,p.endNoise,u,p.H,8*p.H+1,hx,hx',hu,by linarith only [hu₃],hne,p.hH,le_rfl⟩,
    rfl,rfl,hu₁,hu₃.le,by change 3136*(2*u)<ν/6; linarith only [hu₄,hν]⟩

/-- All the parameters are independent of gain, block length and input law. -/
structure Choice where
  k : Constants
  b : Heats
  m : Smoothing k b
  r : ℝ
  δ : ℝ
  fixed : k.c = p.c ∧ k.C₁ = p.C₁ ∧ k.lam = p.price ∧
    b.ξend = p.endNoise ∧ b.H = p.H
  gap : k.ε = p.c*exp 1/4
  angle : 2*k.C₁*k.γ ≤ 1/16
  absorb : 2*k.res + 12*k.θ + 2*k.ν < η k
  terminal : 3/b.ξ*k.res ≤ k.ν/3
  pilot : p.T + k.θ < 1
  width : b.η₀ < p.ηmax
  hr : 0 < r
  hr' : r < 1/8
  rmax : r < p.rmax b.η₀
  hδ : 0 < δ
  hδ' : δ < 1/2
  warm : 1 ≤ m.warm
  unit : 1/r ≤ m.warm
  shared : 32*3/r ≤ m.warm
  pair : p.pair r ≤ m.warm
  decay : m.warm * δ ≤ k.res
  late : p.late b.η₀ r ≤ m.late
  information : FineInformation.lossK r δ b.ξ * m.warm ≤ k.label
  rates : let K := p.error b.ξ b.η₀ r k.θ δ k.γ
          K ≤ k.low ∧ K ≤ k.weak ∧ K ≤ k.fine

theorem choose : Nonempty (Choice p) := by
  obtain ⟨hl, hε, hgap⟩ := price_gap p
  let e := min (1/100 : ℝ) (p.c/2)
  have he : 0 < e := lt_min (by norm_num) (half_pos p.hc)
  let ν := e/8
  have hν : 0 < ν := by unfold ν; positivity
  obtain ⟨b, hend, hH, hu, hw, htime⟩ := heats p hν
  obtain ⟨r, hr, hr'⟩ := exists_between (lt_min (by norm_num : (0:ℝ) < 1/8)
    (p.hr b.η₀ b.η_pos))
  obtain ⟨hr₁, hr₂⟩ := lt_min_iff.mp hr'
  let W := max 1 (max (1/r) (max (32*3/r) (p.pair r)))
  let L := max 0 (p.late b.η₀ r)
  have hW : 1 ≤ W := le_max_left _ _
  have hL : 0 ≤ L := le_max_left _ _
  obtain ⟨ρ, hρ, hρ', hρ''⟩ := small_mul (3/b.ξ)
    (show (0:ℝ) < ν/40000 by positivity) (show (0:ℝ) < ν/3 by positivity)
  obtain ⟨θ, hθ, hθ', ha⟩ := small_mul (3136*(1+L)*2)
    (lt_min (sub_pos.mpr p.hT) (lt_min (by norm_num : (0:ℝ) < 1/2)
      (show 0 < ν/12 by positivity))) (show (0:ℝ) < ν/3 by positivity)
  obtain ⟨hθ₁, hθ'⟩ := lt_min_iff.mp hθ'
  obtain ⟨hθ₂, hθ₃⟩ := lt_min_iff.mp hθ'
  obtain ⟨δ, hδ, hδ', hd⟩ := small_mul W (by norm_num : (0:ℝ) < 1/2) hρ
  obtain ⟨γ, hγ, _, hang⟩ := small_mul (2*p.C₁) one_pos (by norm_num : (0:ℝ) < 1/16)
  let E := p.error b.ξ b.η₀ r θ δ γ
  let K := max 0 E
  have hK : 0 ≤ K := le_max_left _ _
  have hE : E ≤ K := le_max_right _ _
  let Y := FineInformation.lossK r δ b.ξ * W
  have hY : 0 ≤ Y := mul_nonneg (FineInformation.lossK_pos hr hδ b.ξ_pos).le
    (zero_le_one.trans hW)
  let k : Constants := ⟨p.c,p.C₁,γ,ν,θ,p.price,p.c*exp 1/4,ρ,Y,K,K,K,
    p.hc,p.hC,hγ,hν.le,hθ.le,by linarith only [hθ₂],hl.le,hε,hgap,hρ.le,hY,hK,hK,hK⟩
  have ht : 3136*(2*b.η₀ + 2*ρ) < ν/3 := by linarith only [htime,hρ',hν]
  let m : Smoothing k b := ⟨W,L,zero_le_one.trans hW,hL,hθ₂.le,hθ,hw,ht,
    by change 3136*(1+L)*2*θ ≤ ν/3; exact ha.le⟩
  have hs : 2*ρ + 12*θ + 2*ν < e := by
    have eq : ν = e/8 := rfl
    linarith only [hρ',hθ₃,hν,eq]
  exact ⟨⟨k,b,m,r,δ,⟨rfl,rfl,rfl,hend,hH⟩,rfl,hang.le,hs,hρ''.le,
    by change p.T + θ < 1; linarith only [hθ₁], hu,hr,hr₁,hr₂,hδ,hδ',hW,
    (le_max_left _ _).trans (le_max_right _ _),
    ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _),
    ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _),
    hd.le,le_max_right _ _,le_rfl,
    hE,hE,hE⟩⟩

namespace Choice

variable {p} (a : Choice p) {v : Reference} {d : ℝ}

/-- The fixed scales work simultaneously at every reference under the gain cutoff. -/
def scales (hv : Valid v d) (hg : v.g < a.r/6) : FrameClean.Scales a.k v :=
  ⟨a.r,a.δ,a.b.ξ,a.m.warm,a.m.pilot_pos,a.hr,a.hr',a.hδ,a.b.ξ_pos,a.b.ξ_lt,
    a.warm,a.information,
    by linarith only [hg,mul_le_mul_of_nonneg_left hv.near.r_hi hv.hg.le],
    mul_nonneg hv.hg.le (by linarith only [hv.near.r_lo])⟩

end Choice

end Six.FrameParameters
