import Letters.Scales
import Letters.Averaging

/-! The cutoff and all error bounds are uniform over the state and its
dimension. Set the heating variance to N⁶. The power ratio is 1/N, so
the common, private and output estimates each cost at most a constant
times the square of that ratio. -/
noncomputable section

namespace Letters.Channel

open Real Comparison Separation Price Averaging Letters.Localization

def remainder (g : ℝ) (k : ℕ) (B R Z : ℝ) :=
  B * (|lossCoeff g (η k)| * k) - γ g (η k) * Z + m g (η k) * (Z + R + 34)

variable {g B R Z E : ℝ} {k N : ℕ}

private theorem log_cancel {p q : ℝ} (hg : 0 < g) (hp : 0 < p) (hq : 0 < q) (β : ℝ) :
    L g + β * log (g^2*q) + L g + (1-β)*log (g^2*p) + β*(log (p/q)-1) = log p - β := by
  rw [L, log_mul (by positivity) hq.ne', log_mul (by positivity) hp.ne',
    log_div hp.ne' hq.ne', log_pow]
  push_cast
  ring

private theorem scale_cost {δ t p q : ℝ} (hg : 1/4 ≤ g) (ht : 2 ≤ t)
    (hd : 0 < δ) (hq : 0 < q) (hpq : q ≤ p)
    (hinv : 1/q ≤ δ^8) (htδ : t*δ^8 = δ^2) :
    δ^8 + 2*t/(g^2*q) ≤ 33*δ^2 ∧ δ^8 + 2*t/(g^2*p) ≤ 33*δ^2 := by
  have hg' : 0 < g := by linarith
  have ht' : 0 < t := by linarith
  have h₀ : δ^8 ≤ δ^2 := htδ ▸ le_mul_of_one_le_left (by positivity) (show 1 ≤ t by linarith)
  have h₁ : 2 / g^2 ≤ 32 := (div_le_iff₀ (by positivity)).mpr (by nlinarith)
  have h₂ : δ^8 + 2*t/(g^2*q) ≤ 33*δ^2 := by
    have hh := mul_le_mul h₁ (mul_le_mul_of_nonneg_left hinv ht'.le)
      (by positivity) (by norm_num)
    rw [htδ, show 2 / g^2 * (t * (1/q)) = 2*t/(g^2*q) by ring] at hh
    linarith only [h₀,hh]
  exact ⟨h₂, le_trans (add_le_add le_rfl
    (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_left hpq (sq_nonneg _)))) h₂⟩

/-- Price the three sum bounds. J and J' are the two active traces
at variance one. The two ℓ terms use the heated variance. -/
theorem priced (hg : 1/4 ≤ g) (hg1 : g < 1) (hB : 0 ≤ B) (hR : 0 ≤ R)
    {ε : ℝ} (h : Scales g k E N)
    (hE : E = ε / (1 + |remainder g k B R Z|))
    {S T D₁ D₂ Λ₀ e₁ e₂ Δ ℓ₁ ℓ₂ J J' β : ℝ}
    (hβ : β ∈ Set.Icc (0:ℝ) 1) (he₁ : 0 ≤ e₁) (he₂ : 0 ≤ e₂)
    (haff : S + T = Λ₀ - e₁ - e₂ - Δ)
    (hloss : e₁ + e₂ + Δ ≤ lossCoeff g (η k) * log (P k N) / Q k N)
    (hJ : J + J' ≤ R * Δ)
    (hheat : (1-g)*(ℓ₁+ℓ₂) ≤ g*Q k N*((1+B/√((N:ℝ)^6))*Δ))
    (hS : log (P k N) + g * (Q k N/P k N) + β*L g - Z*(Q k N/P k N)^2 ≤ S)
    (hT : (g⁻¹-g)*(Q k N/P k N)-2*L g*β-Z*(Q k N/P k N)^2 ≤ T-S)
    (h₁ : D₁ ≤ L g + β*log (g^2*Q k N) + ((N:ℝ)^6-1)*J +
      β * ((Q k N/P k N)^8 + 2*(N:ℝ)^6/(g^2*Q k N)) +
      g*(1+η k)*ℓ₁ + (Q k N/P k N)^2)
    (h₂ : D₂ ≤ L g + (1-β)*log (g^2*P k N) + ((N:ℝ)^6-1)*J' +
      (1-β) * ((Q k N/P k N)^8 + 2*(N:ℝ)^6/(g^2*P k N)) +
      β*(log (P k N/Q k N)-1) + g*(1+η k)*ℓ₂) :
    F g (η k) (Q k N) S T (D₁+D₂) ≤ Λ₀ - (4*C g/(1+η k)-ε)/P k N := by

  have hg₀ : 0 < g := by linarith
  have he : 0 ≤ η k := by unfold η; positivity
  let δ := Q k N/P k N
  let t := (N:ℝ)^6
  have hd : 0 < δ := h.hδ
  have ht : 2 ≤ t := h.ht
  have hp := h.hP
  have hq := h.hQ
  have hpq := (div_le_one hp).mp h.δ_le_one
  have hδ : t*δ^8 = δ^2 := h.tδ
  have hΔ' : Δ ≤ δ^8 := le_trans (by linarith only [he₁,he₂,hloss] :
    Δ ≤ lossCoeff g (η k) * log (P k N) / Q k N) h.lossQ
  have htime : (t-1)*J+(t-1)*J' ≤ R*δ^2 := by
    calc
      _ = (t-1)*(J+J') := by ring
      _ ≤ t*(R*δ^8) := by
        exact (mul_le_mul_of_nonneg_left (hJ.trans (mul_le_mul_of_nonneg_left hΔ' hR))
          (by linarith)).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
      _ = _ := by rw [mul_left_comm, hδ]
  obtain ⟨hl,hr⟩ := scale_cost hg ht hd hq hpq h.invQ hδ
  have hcommon : D₁+D₂-S ≤ g*(1+η k)*(ℓ₁+ℓ₂)-(1+L g)*β-g*δ+(Z+R+34)*δ^2 := by
    unfold δ t at *
    linarith only [h₁,h₂,hS,htime,log_cancel hg₀ hp hq β,
      mul_le_mul_of_nonneg_left hl hβ.1, mul_le_mul_of_nonneg_left hr (sub_nonneg.mpr hβ.2)]
  have hcost : A g*(ℓ₁+ℓ₂) - B*(|lossCoeff g (η k)| * k)*δ^2 ≤ Q k N*Δ := by
    have hu : Q k N*Δ ≤ lossCoeff g (η k) * log (P k N) := by
      rw [mul_comm, ← le_div_iff₀ hq]
      linarith only [hloss,he₁,he₂]
    have hi := mul_le_mul_of_nonneg_left
      ((div_le_div_of_nonneg_right hu (sqrt_nonneg _)).trans h.lossT) hB
    have hw := (mul_le_mul_iff_right₀ hg₀).mp (show
        g * (A g * (ℓ₁ + ℓ₂)) ≤ g * (Q k N * ((1+B/√((N:ℝ)^6))*Δ)) by
      rw [← mul_assoc g, show g*A g = 1-g by unfold A; field_simp, ← mul_assoc]
      exact hheat)
    unfold δ
    linear_combination hi + hw
  refine unscale hq (certificate hg₀ hg1 he hq he₁ he₂ haff hcost hT hcommon) ?_
  have hsmall : δ ≤ ε / (1 + |remainder g k B R Z|) := h.small.trans_eq hE
  have hu := (le_div_iff₀ (by positivity : 0 < 1 + |remainder g k B R Z|)).mp hsmall
  have hh : remainder g k B R Z * δ ≤ ε := by
    have hmul := mul_le_mul_of_nonneg_left (le_abs_self (remainder g k B R Z)) hd.le
    linarith only [hu,hmul,hd]
  have hfin := mul_le_mul_of_nonneg_right hh hd.le
  unfold remainder δ at *
  linarith only [hfin]

end Letters.Channel
