import Six.OutputSecondLast
import Six.OutputAxesProduct

/-! The two disclosures after the direct pilot. Split the remaining
coordinates, remove the direct residual at the zero endpoint and charge
the shared component against the label of the interfering word. -/

noncomputable section
namespace Six.OutputSecond
open Letters.Channel GaussianInputs MeasureTheory ProbabilityTheory InformationTheory Real
open scoped ENNReal

variable {Ω Ξ U W Z A B : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    [MeasurableSpace U] [MeasurableSpace W] [MeasurableSpace Z] [MeasurableSpace A]
    [MeasurableSpace B] [StandardBorelSpace U] [Nonempty U]
    [StandardBorelSpace B] [Nonempty B]
    (μ : Measure Ω) (ν : Measure Ξ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {n r m b h q : ℕ} (x : Word n) (J : Space n ≃ᵐ Space r × Space m)
    (F G : Space r × Space m ≃ᵐ Space b × Space h) (H : Space r ≃ᵐ Space b × Space q)
    {C : Ω → U} {O : Ω → Space r × Space m} {L : Ω → B}
    {K : Ξ → W} {N : Ξ → Z} {V : Ξ → Space r} {M : W × Z → Space b}
    {tag : W × Z → A} {T : Space h × Ξ → Space q} {g a : ℝ}

local notation "P" => Measure.prod ν μ
local notation "CN" => (fun z => (C z,L z))
local notation "X" => (Prod.fst ∘ F ∘ O)
local notation "Y" => (Prod.snd ∘ F ∘ O)
local notation "X₀" => (Prod.fst ∘ G ∘ O)
local notation "Y₀" => (Prod.snd ∘ G ∘ O)
local notation "D" => (fun z : Ξ × Ω => V (Prod.fst z) + a • Prod.fst (O (Prod.snd z)))
local notation "S" => (fun z : Ξ × Ω => ((K (Prod.fst z),C (Prod.snd z)),N (Prod.fst z)))
local notation "E" => (Prod.snd ∘ H ∘ D)
local notation "T₀" => (fun z => (S z,E z))
local notation "R" => (fun z : Ξ × Ω => X (Prod.snd z) + a⁻¹ • (Prod.fst (H (V (Prod.fst z))) - M (K (Prod.fst z),N (Prod.fst z))))
local notation "K₀" => (fun z => tag (K z,N z))
local notation "L₀" => (fun z : Ξ × Ω => (K₀ (Prod.fst z),L (Prod.snd z)))

private theorem observed_finite (hc : Measurable C) (ho : Measurable O) (hl : Measurable L)
    (hj : (x.law 1).map J = μ.map O) (hs : n = r+m)
    (hn : ∀ z, ‖(J z).1‖^2 + ‖(J z).2‖^2 = ‖z‖^2)
    (hf : (normal n 1).map J = (normal r 1).prod (normal m 1))
    (hi : mi μ O CN ≠ ∞) :
    MemLp (Prod.fst ∘ O) 2 μ ∧ givenD μ C (Prod.fst ∘ O) (normal r 1) ≠ ∞ := by
  let : IsProbabilityMeasure (μ.map O) :=
    (Measure.isProbabilityMeasure_map_iff ho.aemeasurable).mpr inferInstance
  have hfull := (mi_swap μ (hc.prodMk hl) ho).trans_ne hi
  have hc' : mi μ CN O = mi μ C O + HeatShift.conditionalInfo μ C O L :=
    information_chain μ (μ.map O) hc ho hl
  have hh := (ENNReal.add_ne_top.mp (hc'.symm.trans_ne hfull)).1
  obtain ⟨hb,_,hk,_⟩ := split_output μ x J one_pos ho.fst ho.snd hs hn hf hj
  exact ⟨hb,(pair_chain μ hc ho.fst ho.snd hk hh).1⟩

private theorem close_bound {z f l r t c d y u i p v : ℝ}
    (h₁ : z = f + l + r + t)
    (h₂ : i + l + r ≤ c - d + y + u)
    (h₃ : d = p) (h₄ : u = v) :
    z + i ≤ f + (c - p) + v + t + y := by
  linarith only [h₁,h₂,h₃,h₄]

set_option maxHeartbeats 650000 in
theorem remaining (hg : 0 < g) (ha : a^2 = g)
    (hc : Measurable C) (ho : Measurable O) (hl : Measurable L)
    (hj : (x.law 1).map J = μ.map O) (hs : n = r+m)
    (hn : ∀ z, ‖(J z).1‖^2 + ‖(J z).2‖^2 = ‖z‖^2)
    (hf : (normal n 1).map J = (normal r 1).prod (normal m 1))
    (hi : mi μ O CN ≠ ∞)
    (hs' : r+m = b+h)
    (hnf : ∀ z, ‖(F z).1‖^2 + ‖(F z).2‖^2 = ‖z.1‖^2 + ‖z.2‖^2)
    (hng : ∀ z, ‖(G z).1‖^2 + ‖(G z).2‖^2 = ‖z.1‖^2 + ‖z.2‖^2)
    (hf' : ((normal r 1).prod (normal m 1)).map F = (normal b 1).prod (normal h 1))
    (hg' : ((normal r 1).prod (normal m 1)).map G = (normal b 1).prod (normal h 1))
    (hx : ∀ z, (F z).1 = (H z.1).1)
    (hv : Measurable V) (hk : Measurable K) (hn' : Measurable N) (hm : Measurable M)
    (hv' : MemLp V 2 ν) (hm' : MemLp (fun z => M (K z,N z)) 2 ν)
    (hr : r = b + q) (hp : ∀ z, ‖(H z).1‖^2 + ‖(H z).2‖^2 = ‖z‖^2)
    (hh : ∀ t, (normal r t).map H = (normal b t).prod (normal q t))
    (hadd : ∀ z z', H (z+z') = H z + H z') (hsmul : ∀ z, H (a • z) = a • H z)
    (ht : Measurable tag) (hT : Measurable T) (he : ∀ z, E z = T (Y z.2,z.1))
    {clean shared : ℝ}
    (hclean : MemLp Y₀ 2 μ → conditionalKL μ Y₀ (fun z => (CN z,X₀ z)) 1 ≠ ∞ →
      conditionalH μ Y₀ (fun z => (CN z,X₀ z)) 1 = clean)
    (hshared : givenD P L₀ E (normal q g) ≠ ∞ → sideH P L₀ E g = shared) :
    mi μ O C ≠ ∞ ∧ MemLp X 2 μ ∧ conditionalKL μ X CN 1 ≠ ∞ ∧
    conditionalKL P R T₀ 1 ≠ ∞ ∧ conditionalKL P (X ∘ Prod.snd) T₀ 1 ≠ ∞ ∧
    sideH P S D g + 2 * (mi μ O C).toReal ≤
      b * log g + (x.H 1 - clean) + shared +
      (conditionalH P R T₀ 1 - conditionalH P (X ∘ Prod.snd) T₀ 1) +
      (conditionalH μ X CN 1 - conditionalH μ X₀ CN 1) := by
  obtain ⟨hb,hk'⟩ := observed_finite μ x J hc ho hl hj hs hn hf hi
  have h := sideH_endpoint_prod μ ν H hg ha hv ho.fst hk hc hn' hm hv' hb hm' hr hp hh
    hadd hsmul hk'
  have hex : Prod.fst ∘ H ∘ (fun z => (O z).1) = X := funext fun z => (hx (O z)).symm
  rw [hex] at h
  obtain ⟨hr',hx',he',hd⟩ := h
  let select := fun z : ((W × U) × Z) × Space b => ((z.1.1.2,z.2),tag (z.1.1.1,z.1.2))
  have hsel : Measurable select := (measurable_fst.fst.snd.prodMk measurable_snd).prodMk
    (ht.comp (measurable_fst.fst.fst.prodMk measurable_fst.snd))
  have hS : Measurable S := ((hk.comp measurable_fst).prodMk
    (hc.comp measurable_snd)).prodMk (hn'.comp measurable_fst)
  have hSX := hS.prodMk ((F.measurable.comp ho).fst.comp measurable_snd)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ :=
    last_price μ ν x J F G hc ho hl hj (hs.trans hs')
      (fun z => (hnf (J z)).trans (hn z)) (fun z => (hng (J z)).trans (hn z))
      (by rw [hf,hf']) (by rw [hf,hg']) hi (ht.comp (hk.prodMk hn')) hT he hSX hsel
      (fun _ => rfl) he'
  exact ⟨h₁,h₂,h₃,hr',hx',close_bound hd h₇ (hclean h₄ h₅) (hshared h₆)⟩

end Six.OutputSecond
