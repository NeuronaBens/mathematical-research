import Mathlib.Tactic.FinCases
import FromSources

/- Formulation from V6, pp. 64-68. No definitions from the project are used
   in the statement or the seven definitions on which it depends. -/
noncomputable section
namespace V6Audit
open Finset
abbrev W (n q : ℕ) := Fin n → Fin q
abbrev Change (n q : ℕ) := Equiv.Perm (Fin n) × (Fin n → Equiv.Perm (Fin q))
variable {q n : ℕ}

def mass (K : Fin q → Fin q → ℝ) (x y : W n q) : ℝ :=
  (∏ i, K (x i) (y i)) / (q:ℝ)^n

def pairMass (K : Fin q → Fin q → ℝ) (F : Equiv.Perm (W n q)) (i : Fin n)
    (a b : Fin q) : ℝ :=
  ∑ x, ∑ y, if (F x i, F y i) = (a,b) then mass K x y else 0

def delta (K : Fin q → Fin q → ℝ) (F : Equiv.Perm (W n q)) : ℝ :=
  ((∑ x : W n q, ∑ y : W n q, mass K x y *
      Real.log (mass K x y / ((1/(q:ℝ))^2)^n)) -
    ∑ i, ∑ a, ∑ b, pairMass K F i a b *
      Real.log (pairMass K F i a b / (1/(q:ℝ))^2)) / n

def errorFor (F : Equiv.Perm (W n q)) (s : Change n q) : ℝ :=
  ((∑ x : W n q, ∑ i, if F x i = s.2 i (x (s.1 i)) then (0:ℝ) else 1) /
    (q:ℝ)^n) / n

def distance (F : Equiv.Perm (W n q)) : ℝ :=
  (univ : Finset (Change n q)).inf' univ_nonempty (errorFor F)

private def zipXY : (W n q × W n q) ≃ Indicios.Movie n q where
  toFun z i := (z.1 i,z.2 i)
  invFun w := (fun i => (w i).1, fun i => (w i).2)
  left_inv _ := rfl
  right_inv _ := rfl

open Indicios

private theorem joint_formula (K : Fin q → Fin q → ℝ) (x y : W n q) :
    joint n K (zipXY (x,y)) = mass K x y := by
  simp [joint,tensor,pairLaw,zipXY,mass,Finset.prod_div_distrib]

private theorem site_formula (K : Fin q → Fin q → ℝ) (F : Equiv.Perm (W n q))
    (i : Fin n) (a b : Fin q) : marg (coded K F) i (a,b) = pairMass K F i a b := by
  unfold marg push
  rw [← (both F).sum_comp, ← zipXY.sum_comp, Fintype.sum_prod_type]
  unfold pairMass
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  unfold coded
  rw [Equiv.symm_apply_apply, joint_formula]
  split
  · next h => exact (if_pos h).symm
  · next h => exact (if_neg h).symm
  all_goals simp

theorem loss_formula (K : Fin q → Fin q → ℝ) (F : Equiv.Perm (W n q)) :
    budget K F / n = delta K F := by
  unfold delta budget wholeInfo KL
  rw [← zipXY.sum_comp, Fintype.sum_prod_type]
  congr 1
  apply congrArg₂ (· - ·)
  · refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    rw [joint_formula]
    simp [tensor,baseLaw]
  · refine sum_congr rfl fun i _ => ?_
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    rw [site_formula]
    rfl

/-- One positive constant per kernel, before n and F. -/
theorem page68 (K : Fin q → Fin q → ℝ) (prime : q.Prime)
    (symm : ∀ i j, K i j = K j i)
    (positive : ∀ i j, 0 < K i j)
    (stochastic : ∀ i, ∑ j, K i j = 1)
    (definite : ∀ g : Fin q → ℝ, (∃ i, g i ≠ 0) →
      0 < ∑ i, ∑ j, g i * K i j * g j) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 0 < n → ∀ F : Equiv.Perm (W n q),
      c * distance F ≤ delta K F := by
  obtain ⟨c,hc,H⟩ := Indicios.Rigidity.solved K
    ⟨prime,symm,positive,stochastic,definite⟩
  refine ⟨c,hc,?_⟩
  intro n hn F
  obtain ⟨π,σ,h⟩ := H n hn F
  have hd : distance F ≤ errorFor F (π,σ) :=
    inf'_le _ (mem_univ _)
  apply le_trans (mul_le_mul_of_nonneg_left hd hc.le)
  rw [← loss_formula, errorFor, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right h (Nat.cast_nonneg _)

#print axioms page68
end V6Audit
end

namespace V6Audit
noncomputable section
def ternary (i j : Fin 3) : ℝ :=
  if i = 0 then (if j = 0 then 14/20 else if j = 1 then 4/20 else 2/20)
  else if i = 1 then (if j = 0 then 4/20 else if j = 1 then 11/20 else 5/20)
  else (if j = 0 then 2/20 else if j = 1 then 5/20 else 13/20)

theorem page102 :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 0 < n → ∀ F : Equiv.Perm (W n 3),
      c * distance F ≤ delta ternary F := by
  apply page68 ternary (by decide)
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [ternary]
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [ternary]
  · intro i
    fin_cases i <;> norm_num [Fin.sum_univ_succ, ternary, show (2:Fin 3) ≠ 1 by decide]
  · intro g hg
    have hp : 0 < (g 0)^2+(g 1)^2+(g 2)^2 := by
      obtain ⟨i,hi⟩ := hg
      have hh := sq_pos_of_ne_zero hi
      have cases3 : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 := by decide
      rcases cases3 i with rfl | rfl | rfl <;>
        linarith only [hh,sq_nonneg (g 0),sq_nonneg (g 1),sq_nonneg (g 2)]
    norm_num [Fin.sum_univ_succ, ternary, show (2:Fin 3) ≠ 1 by decide]
    linarith only [hp,sq_nonneg (g 0),sq_nonneg (g 2),sq_nonneg (g 0 + g 1),
      sq_nonneg (g 0 + g 2),sq_nonneg (g 1 + g 2)]

#print axioms page102
end
end V6Audit
