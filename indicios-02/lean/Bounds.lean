import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/- Arithmetic and the last aggregation steps only. The hypotheses describing
   probability, the spectral estimates and the derivative variance bounds
   are supplied in the accompanying mathematical arguments. -/
namespace IndiciosPrincipal

theorem ternaryFinal {B D V N : ℝ} (hB : 0 ≤ B)
    (hV : V ≤ 52*B) (hN : (42/100)*N ≤ 5*256*B + 106*V)
    (hD : D ≤ 88*V + (2/3)*N) :
    D ≤ 16000 * B := by
  linarith

theorem ternaryPair {L eps : ℝ} (h : 9*(L-eps)^2 ≤ 192*L*eps)
    (he : 0 ≤ eps) : L ≤ 24 * eps := by
  by_contra! hcase
  have h1 := mul_pos (sub_pos.mpr hcase) (show 0 < 9*L+6*eps by linarith)
  nlinarith [sq_nonneg eps]

theorem lapComparison {s V : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 7/100)
    (hv : 0 ≤ V) :
    (1+s/(1-2*s)) * (53+26+6*s*44)*V ≤ 106*V := by
  apply mul_le_mul_of_nonneg_right _ hv
  have h : 0 < 1-2*s := by linarith
  have h1 : s/(1-2*s) ≤ 7/86 := (div_le_iff₀ h).mpr (by linarith)
  have h2 := mul_le_mul_of_nonneg_right
    (add_le_add (le_refl (1:ℝ)) h1) (show 0 ≤ 53+26+6*s*44 by positivity)
  linarith

theorem padding {m H R C : ℝ} (h : H ≤ m / 20)
    (hc : m - 4*H ≤ R) (hu : R ≤ (m+4*H)/2+2*C) :
    m/10 ≤ C := by linarith

theorem varianceLower {v t : ℝ} (hv : 0 ≤ v) (ht : t ≤ 4)
    (hl : 1/100 < t*v) : (1:ℝ)/160000 < v^2 := by
  have h : 1/400 < v := by nlinarith
  nlinarith

theorem varianceUpper (eta delta : ℝ) (h : eta = 1/10^10) (h' : delta = 1/10^40) :
    3 * (2*(4*(eta+2*delta)+3*delta/eta)
         +2*(8/eta^2)^2*delta^2
         +4*((8/eta^2)^2+(15/eta^3)^2)*delta^2) < 1/10^8 := by
  rw [h,h']
  norm_num

theorem obstruction {m H C R V : ℝ} (hm : 0 < m)
    (hc : m - 4*H ≤ R) (hu : R ≤ (m+4*H)/2+2*C)
    (hlo : C/160000 ≤ V) (hhi : V ≤ m/10^8) : m/20 < H := by
  by_contra! hh
  linarith [padding hh hc hu]

theorem collectiveFinal {m H W J U a : ℝ}
    (hW : W ≤ m+H) (hH : m ≤ 20*H) (h0 : 0 ≤ H)
    (hu : (1/10^6)*(1/10^40)^3*H ≤ U)
    (hJ : J ≤ W) (ha : 0 ≤ a) :
    (a+1/10^128)*J ≤ a*W + U := by
  have h := mul_le_mul_of_nonneg_left hJ ha
  linarith

theorem lagFinal {D B n E b t c q r u : ℝ}
    (hb : 0 < b) (hr : 0 < r) (hu : 0 < u)
    (hd : D ≤ 8*B/b+n)
    (hg : r*n ≤ t*B+32*c*B/b+(q+r)*E)
    (he : E ≤ B/u) (hq : 0 ≤ q) :
    D ≤ (8/b+(t+32*c/b+(q+r)/u)/r)*B := by
  have h1 := mul_le_mul_of_nonneg_left he (show 0 ≤ q+r by positivity)
  have hn : n ≤ (t*B+32*c*B/b+(q+r)*(B/u))/r :=
    (le_div_iff₀ hr).mpr (by linarith only [hg,h1])
  refine hd.trans ?_
  refine (add_le_add (le_refl (8*B/b)) hn).trans ?_
  apply le_of_eq
  field_simp
  ring


/-- One fibre of a Boolean function. s is the background sum, h the weight,
    u and v are the values on the positive and negative endpoints. -/
theorem compensation {s h d d₀ u v : ℝ} (hh : 0 ≤ h)
    (h0 : d₀ ≤ h/2) (hd : d ≤ d₀)
    (hc : d ≤ max 0 (h-|s|))
    (hu : u = 1 ∨ u = -1) (hv : v = 1 ∨ v = -1) :
    d ≤ (|s+h|+|s-h| - (u*(s+h)+v*(s-h)))/2 + d₀*((u-v)/2) := by
  have ha : h ≤ (|s+h|+|s-h|)/2 := by
    linarith [le_abs_self (s+h),neg_le_abs (s-h)]
  have hb : |s| ≤ (|s+h|+|s-h|)/2 := by
    apply abs_le.mpr
    constructor
    · linarith [neg_le_abs (s+h),neg_le_abs (s-h)]
    · linarith [le_abs_self (s+h),le_abs_self (s-h)]
  have hmax : max 0 (h-|s|) ≤ (|s+h|+|s-h|)/2 - |s| :=
    max_le (by linarith) (by linarith)
  rcases hu with rfl|rfl <;> rcases hv with rfl|rfl <;>
    linarith [le_abs_self s,neg_le_abs s]


private theorem absSinPos {x : ℝ} (hx : 0 ≤ x) : |Real.sin x| ≤ x := by
  by_cases h : x ≤ 1
  · have tx : |x| ≤ 1 := by rwa [abs_of_nonneg hx]
    have ht := Real.sin_bound tx
    rw [abs_of_nonneg hx] at ht
    have h3 : 0 ≤ x^3 := by positivity
    have h4 : x^4 ≤ x^3 := by
      rw [pow_succ]
      exact mul_le_of_le_one_right h3 h
    have h2 : x^3 ≤ x := by
      simpa using (pow_le_pow_of_le_one hx h (show 1 ≤ (3 : ℕ) by decide))
    rw [abs_le] at ht ⊢
    constructor <;> linarith
  · exact (Real.abs_sin_le_one x).trans (le_of_not_ge h)

private theorem absSin (x : ℝ) : |Real.sin x| ≤ |x| := by
  rcases le_total 0 x with h|h
  · rw [abs_of_nonneg h]; exact absSinPos h
  · have t := absSinPos (neg_nonneg.mpr h)
    rwa [Real.sin_neg, abs_neg, ← abs_of_nonpos h] at t

/-- A column tested on one pair of opposite endpoints. -/
theorem fibre {t r : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 4)
    (hr : t*r = Real.pi/2) (x y : ℝ) :
    (Real.cos (t*x)+Real.cos (t*y))/2 ≤
      800*((x-y)/2-r)^2 + 1/200 := by
  let u := (x+y)/2
  let v := (x-y)/2
  have he : (Real.cos (t*x)+Real.cos (t*y))/2 =
      Real.cos (t*u) * Real.cos (t*v) := by
    have hx : t*x = t*u+t*v := by dsimp [u,v]; ring
    have hy : t*y = t*u-t*v := by dsimp [u,v]; ring
    rw [hx,hy,Real.cos_add,Real.cos_sub]
    ring
  have hc : Real.cos (t*v) = -Real.sin (t*(v-r)) := by
    rw [mul_sub,hr,Real.sin_sub,Real.cos_pi_div_two,Real.sin_pi_div_two]
    ring
  rw [he,hc]
  calc
    _ ≤ |Real.cos (t*u) * -Real.sin (t*(v-r))| := le_abs_self _
    _ ≤ 4*|v-r| := by
      rw [abs_mul,abs_neg]
      have h : |Real.sin (t*(v-r))| ≤ |t*(v-r)| := absSin _
      rw [abs_mul,abs_of_nonneg ht] at h
      exact le_trans (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _))
        (h.trans (mul_le_mul_of_nonneg_right ht' (abs_nonneg _)))
    _ ≤ 800*((x-y)/2-r)^2 + 1/200 := by
      change 4*|v-r| ≤ 800*(v-r)^2 + 1/200
      nlinarith only [sq_nonneg (400*|v-r|-1),sq_abs (v-r)]

/-- The lower variance step on any finite collection of fibres, without
    the probabilistic translation from the product of cosines. -/
theorem cosine_obstruction {ι : Type*} [Fintype ι] {t r : ℝ}
    (ht : 0 ≤ t) (ht' : t ≤ 4) (hr : t*r = Real.pi/2)
    (x y : ι → ℝ)
    (h : (Fintype.card ι : ℝ)/100 <
      ∑ i, (Real.cos (t*x i)+Real.cos (t*y i))/2) :
    (Fintype.card ι : ℝ)/160000 < ∑ i, ((x i-y i)/2-r)^2 := by
  have H := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => fibre ht ht' hr (x i) (y i))
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul] at H
  linarith

end IndiciosPrincipal
#print axioms IndiciosPrincipal.ternaryFinal
#print axioms IndiciosPrincipal.ternaryPair
#print axioms IndiciosPrincipal.lapComparison
#print axioms IndiciosPrincipal.varianceLower
#print axioms IndiciosPrincipal.varianceUpper
#print axioms IndiciosPrincipal.obstruction
#print axioms IndiciosPrincipal.collectiveFinal
#print axioms IndiciosPrincipal.lagFinal

#print axioms IndiciosPrincipal.compensation
#print axioms IndiciosPrincipal.cosine_obstruction
