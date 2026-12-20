import Letters.PriceLimit
import Letters.ScaledRegime

/-! The short-letter price for proportional changes in the two power
budgets. The scale estimates use the same ratio and the same tolerance
as in the integer-power bound. -/
noncomputable section

namespace Letters.Channel

open Real Comparison Separation Price Averaging Letters.Localization

variable {g B R Z E l : ℝ} {k N : ℕ}

private theorem heating_allowance {δ t q : ℝ} (hg : 1/4 ≤ g) (ht : 2 ≤ t)
    (hinv : 1/q ≤ δ^8) (htδ : t*δ^8 = δ^2) :
    δ^8 + 2*t/(g^2*q) ≤ 33*δ^2 := by
  have ht' : 0 < t := by linarith
  have hg' : 0 < g := by linarith
  have h₀ : δ^8 ≤ δ^2 := htδ ▸ le_mul_of_one_le_left (by positivity) (show 1 ≤ t by linarith)
  have h₁ : 2 / g^2 ≤ 32 := (div_le_iff₀ (by positivity)).mpr (by nlinarith)
  have hh := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hinv ht'.le)
    (by positivity : 0 ≤ 2/g^2)
  rw [htδ, show 2 / g^2 * (t * (1/q)) = 2*t/(g^2*q) by ring] at hh
  linarith only [h₀,hh,mul_le_mul_of_nonneg_right h₁ (sq_nonneg δ)]

/-- Price the three sum bounds. J and J' are the two active traces
at variance one. The two ℓ terms use the heated variance. -/
theorem scaled_priced (hg : 1/4 ≤ g) (hg1 : g < 1) (hB : 0 ≤ B) (hR : 0 ≤ R)
    {ε : ℝ} (h : ScaledScales g k E N l)
    (hE : E = ε / (1 + |remainder g k B R Z|))
    {S T D₁ D₂ Λ₀ e₁ e₂ Δ ℓ₁ ℓ₂ J J' β : ℝ}
    (hβ : β ∈ Set.Icc (0:ℝ) 1) (he₁ : 0 ≤ e₁) (he₂ : 0 ≤ e₂)
    (haff : S + T = Λ₀ - e₁ - e₂ - Δ)
    (hloss : e₁ + e₂ + Δ ≤ lossCoeff g (η k) * log (l * P k N) / (l * Q k N))
    (hJ : J + J' ≤ R * Δ)
    (hheat : (1-g)*(ℓ₁+ℓ₂) ≤ g*(l * Q k N)*((1+B/√((N:ℝ)^6))*Δ))
    (hS : log (l * P k N) + g * ((l * Q k N) / (l * P k N)) + β*L g - Z*((l * Q k N) / (l * P k N))^2 ≤ S)
    (hT : (g⁻¹-g)*((l * Q k N) / (l * P k N))-2*L g*β-Z*((l * Q k N) / (l * P k N))^2 ≤ T-S)
    (h₁ : D₁ ≤ L g + β*log (g^2*(l * Q k N)) + ((N:ℝ)^6-1)*J +
      β * (((l * Q k N) / (l * P k N))^8 + 2*(N:ℝ)^6/(g^2*(l * Q k N))) +
      g*(1+η k)*ℓ₁ + ((l * Q k N) / (l * P k N))^2)
    (h₂ : D₂ ≤ L g + (1-β)*log (g^2*(l * P k N)) + ((N:ℝ)^6-1)*J' +
      (1-β) * (((l * Q k N) / (l * P k N))^8 + 2*(N:ℝ)^6/(g^2*(l * P k N))) +
      β*(log ((l * P k N) / (l * Q k N))-1) + g*(1+η k)*ℓ₂) :
    F g (η k) (l * Q k N) S T (D₁+D₂) ≤ Λ₀ - (4*C g/(1+η k)-ε)/(l * P k N) := by

  have hg₀ : 0 < g := by linarith
  have he : 0 ≤ η k := by unfold η; positivity
  let δ := (l * Q k N) / (l * P k N)
  let t := (N:ℝ)^6
  have hd : 0 < δ := h.hδ
  have ht : 2 ≤ t := h.ht
  have hp := h.hP
  have hq := h.hQ
  have hpq := (div_le_one hp).mp h.δ_le_one
  have hδ : t*δ^8 = δ^2 := h.tδ
  have hΔ' : Δ ≤ δ^8 := le_trans (by linarith only [he₁,he₂,hloss] :
    Δ ≤ lossCoeff g (η k) * log (l * P k N) / (l * Q k N)) h.lossQ
  have htime : (t-1)*J+(t-1)*J' ≤ R*δ^2 := by
    calc
      _ = (t-1)*(J+J') := by ring
      _ ≤ t*(R*δ^8) := by
        exact (mul_le_mul_of_nonneg_left (hJ.trans (mul_le_mul_of_nonneg_left hΔ' hR))
          (by linarith)).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
      _ = _ := by rw [mul_left_comm, hδ]
  have hl := heating_allowance hg ht h.invQ hδ
  have hr := heating_allowance hg ht ((one_div_le_one_div_of_le hq hpq).trans h.invQ) hδ
  have hlogs : L g + β * log (g^2*(l * Q k N)) + L g + (1-β)*log (g^2*(l * P k N)) +
      β*(log ((l * P k N) / (l * Q k N))-1) = log (l * P k N) - β := by
    rw [L, log_mul (by positivity) hq.ne', log_mul (by positivity) hp.ne',
      log_div hp.ne' hq.ne', log_pow]
    push_cast
    ring
  have hcommon : D₁+D₂-S ≤ g*(1+η k)*(ℓ₁+ℓ₂)-(1+L g)*β-g*δ+(Z+R+34)*δ^2 := by
    unfold δ t at *
    linarith only [h₁,h₂,hS,htime,hlogs,
      mul_le_mul_of_nonneg_left hl hβ.1, mul_le_mul_of_nonneg_left hr (sub_nonneg.mpr hβ.2)]
  have hcost : A g*(ℓ₁+ℓ₂) - B*(|lossCoeff g (η k)| * k)*δ^2 ≤ (l * Q k N)*Δ := by
    have hu : (l * Q k N)*Δ ≤ lossCoeff g (η k) * log (l * P k N) := by
      rw [mul_comm, ← le_div_iff₀ hq]
      linarith only [hloss,he₁,he₂]
    have hi := mul_le_mul_of_nonneg_left
      ((div_le_div_of_nonneg_right hu (sqrt_nonneg _)).trans h.lossT) hB
    have hw := (mul_le_mul_iff_right₀ hg₀).mp (show
        g * (A g * (ℓ₁ + ℓ₂)) ≤ g * ((l * Q k N) * ((1+B/√((N:ℝ)^6))*Δ)) by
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

