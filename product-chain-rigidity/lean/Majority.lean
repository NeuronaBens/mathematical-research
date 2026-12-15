import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

namespace Indicios.Majority

open Finset

/-- Encode a word by its set of positive positions. -/
def signs {I J : Type} [Fintype J] (A : I → J → ℤ) (S : Finset J) (i : I) : Bool :=
  decide (0 < 2 * (∑ j ∈ S, A i j) - ∑ j, A i j)

def pm (x : ℤ) : Prop := x = 1 ∨ x = -1

private theorem equal_votes {u v w z : ℤ}
    (hu : pm u) (hv : pm v) (hw : pm w) (hz : pm z) :
    decide (0 < 2*(z+(u+(v+(w+v*w)))) - (-1)) =
    decide (0 < 2*(u*z+(u+(v+(w+v*w)))) - (-1)) := by
  unfold pm at *
  rcases hu with rfl|rfl <;> rcases hv with rfl|rfl <;>
    rcases hw with rfl|rfl <;> rcases hz with rfl|rfl <;> decide

/-- Six specified columns suffice for a collision, in any dimension. -/
theorem collision {I J : Type} [Fintype J] [DecidableEq J]
    (A : I → J → ℤ) (hs : ∀ i j, pm (A i j))
    (hr : ∀ i, ∑ j, A i j = -1)
    (a b c e d f : J) (ha : a ∉ ({b,c,e} : Finset J))
    (hb : b ∉ ({c,e} : Finset J)) (hc : c ≠ e)
    (hd : d ∉ ({a,b,c,e} : Finset J)) (hf : f ∉ ({a,b,c,e} : Finset J))
    (hne : d ≠ f) (he : ∀ i, A i e = A i b * A i c)
    (hm : ∀ i, A i f = A i a * A i d) :
    ¬ Function.Injective (signs A) := by
  intro hinj
  have h : signs A {d,a,b,c,e} = signs A {f,a,b,c,e} := by
    funext i
    unfold signs
    rw [sum_insert hd, sum_insert hf, sum_insert ha, sum_insert hb,
        sum_insert (show c ∉ ({e} : Finset J) by simp [hc]), sum_singleton,
        hr i, he i, hm i]
    exact equal_votes (hs i a) (hs i b) (hs i c) (hs i d)
  have heq := hinj h
  have hx : d ∈ ({f,a,b,c,e} : Finset J) := heq ▸ mem_insert_self _ _
  exact hd ((mem_insert.mp hx).resolve_left hne)

/-- Nonnegative probability weights with squared mass one are a point mass. -/
theorem one_coordinate {I : Type} [Fintype I] (v : I → ℝ)
    (hn : ∀ i, 0 ≤ v i) (hu : ∑ i, v i = 1) (hp : ∑ i, v i ^ 2 = 1) :
    ∃ i, v i = 1 := by
  by_contra! h
  have lt (i : I) : v i < 1 :=
    lt_of_le_of_ne (hu ▸ single_le_sum (fun j _ => hn j) (mem_univ i)) (h i)
  have hz : ∑ i, (v i - v i ^ 2) = 0 := by rw [sum_sub_distrib,hu,hp,sub_self]
  have hall := (sum_eq_zero_iff_of_nonneg (fun i _ => by
    nlinarith [hn i,lt i] : ∀ i ∈ univ, 0 ≤ v i - v i ^ 2)).mp hz
  have h0 (i : I) : v i = 0 := by
    by_contra hi
    have hpos := lt_of_le_of_ne (hn i) (Ne.symm hi)
    nlinarith [hall i (mem_univ i),mul_pos hpos (sub_pos.mpr (lt i))]
  simp [h0] at hu

def twoFlips (u v : ℤ) : ℤ := if 0 < -1 - 2*(u+v) then 1 else -1

private theorem vote_identity {u v : ℤ} (hu : pm u) (hv : pm v) :
    2*twoFlips u v = u*v-u-v-1 := by
  unfold pm at *
  rcases hu with rfl|rfl <;> rcases hv with rfl|rfl <;> decide

/-- Orthogonality in the completed matrix gives the three sums equal to -1.
A positive reconstructed score at the third column forces a nonnegative
triple product sum in the completed matrix. -/
theorem triple_bound {I : Type} [Fintype I] (u v w : I → ℤ)
    (hu : ∀ i, pm (u i)) (hv : ∀ i, pm (v i))
    (hs : ∑ i, w i = -1) (hp : ∑ i, u i*w i = -1) (hq : ∑ i, v i*w i = -1)
    (hr : 0 < ∑ i, twoFlips (u i) (v i) * w i) :
    0 ≤ 1 + ∑ i, u i*v i*w i := by
  have eq : 2 * (∑ i, twoFlips (u i) (v i) * w i) =
      ∑ i, (u i*v i*w i - u i*w i - v i*w i - w i) := by
    rw [Finset.mul_sum]
    refine sum_congr rfl (fun i _ => ?_)
    rw [← mul_assoc,vote_identity (hu i) (hv i)]
    ring
  simp only [sum_sub_distrib,hp,hq,hs] at eq
  omega

/-- The 15-column collision in integer notation. -/
def paritySigns (x m : Nat) : Nat :=
  let y := x ^^^ m
  let n := y%2 + y/2%2 + y/4%2 + y/8%2 + y/16%2 + y/32%2 + y/64%2 +
    y/128%2 + y/256%2 + y/512%2 + y/1024%2 + y/2048%2 + y/4096%2 +
    y/8192%2 + y/16384%2
  if 8 ≤ n then 1 else 0

def word15 (x : Nat) : Nat :=
  let b := paritySigns x
  b 21845 + 2*b 26214 + 4*b 13107 + 8*b 30840 + 16*b 11565 + 32*b 7710 +
    64*b 19275 + 128*b 32640 + 256*b 10965 + 512*b 6630 + 1024*b 19635 +
    2048*b 2040 + 4096*b 21165 + 8192*b 24990 + 16384*b 13515

set_option maxRecDepth 10000 in
theorem collision15 : word15 171 = 427 ∧ word15 299 = 427 := by decide +kernel



/-- The input is encoded little endian. A bit set to 1 has sign +1. -/
def vote (x m : Nat) : Nat :=
  let t := x ^^^ m
  let s := t%2 + (t/2)%2 + (t/4)%2 + (t/8)%2 + (t/16)%2 + (t/32)%2 + (t/64)%2
  if s ≥ 4 then 1 else 0

def word7 (x : Nat) : Nat :=
  vote x 85 + 2*vote x 102 + 4*vote x 51 + 8*vote x 120 +
  16*vote x 45 + 32*vote x 30 + 64*vote x 75

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem verify7 : ∀ i : Fin 128, word7 i.val < 128 ∧
    word7 (word7 i.val) = i.val := by decide +kernel

def hadamard7 (i : Fin 128) : Fin 128 := ⟨word7 i.val,(verify7 i).1⟩

theorem involution7 : Function.Involutive hadamard7 :=
  fun i => Fin.ext (verify7 i).2

theorem bijective7 : Function.Bijective hadamard7 :=
  involution7.bijective

end Indicios.Majority

#print axioms Indicios.Majority.bijective7

#print axioms Indicios.Majority.collision
#print axioms Indicios.Majority.triple_bound
#print axioms Indicios.Majority.one_coordinate
#print axioms Indicios.Majority.collision15
