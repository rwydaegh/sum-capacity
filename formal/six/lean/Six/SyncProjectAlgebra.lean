import Six.SyncProjectBase
import Six.HeatScore
import Six.SyncJoinRegression

/-! The projected expression and its components are square integrable
on every letter, including letters of zero prior mass. -/

noncomputable section
namespace Six.SyncProject

open MeasureTheory ProbabilityTheory Letters Letters.Channel Letters.Entropy
  Letters.InformationDerivative SyncJoin Real Finset
open scoped RealInnerProductSpace

variable {n : ℕ} {ι : Type} [Fintype ι] (p : Law ι) (U V : ι → Space n)
    (K : Fin n → ℝ) (β : ℝ) (i : Fin n)

local notation "γ" => stdGaussian (Space n)

theorem coord_lp (x : Space n) (i : Fin n) :
    MemLp (fun z => (x + z) i) 2 γ :=
  ((memLp_const x).add (IsGaussian.memLp_two_id (μ := γ))).continuousLinearMap_comp
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => ℝ) i)

theorem score_memLp (j : ι) :
    MemLp (fun z => score p U K β i (star U K β j + z)) 2 γ := by
  simp only [score,div_eq_inv_mul]
  exact ((Heat.S_lp p (star U K β) j).continuousLinearMap_comp
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => ℝ) i)).const_smul (√(K i+β))⁻¹

theorem Q_memLp (h s : ℝ) (j : ι) :
    MemLp (fun z => Q p U V K β i h s (star U K β j + z)) 2 γ := by
  have hs := score_memLp p U K β i j
  have ha : MemLp (fun z => actual K β i (star U K β j + z)) 2 γ :=
    (coord_lp (star U K β j) i).const_smul (√(K i+β))
  have hv : MemLp (fun z => posterior p U V K β i (star U K β j + z)) 2 γ :=
    SyncJoin.estimate_lp p (star U K β) (fun j => V j i) j
  simp only [Q,div_eq_inv_mul]
  exact ((hs.const_smul ((1+h)*√(K i))).sub
    (((ha.sub (hs.const_smul β)).const_smul h).const_smul (√(K i))⁻¹)).sub
      (hv.const_smul (s-h))

theorem mean_coord (y : Space n) :
    mean p U y V i = MMSE.estimate p U (fun j => V j i) y := by
  let L := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => ℝ) i
  change L (mean p U y V) = _
  rw [mean,map_sum]
  simp only [map_smul,smul_eq_mul]
  rfl

theorem score_eq (y : Space n) :
    score p U K β i y =
      (y i - a K β i * MMSE.estimate p (star U K β) (fun j => U j i) y) / √(K i+β) := by
  rw [score,InformationDerivative.score_eq,PiLp.sub_apply,mean_coord]
  refine congrArg (fun w => (y i - w) / √(K i+β)) ?_
  simp only [MMSE.estimate,star_apply,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

end Six.SyncProject
