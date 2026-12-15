import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/- Analytic estimates adapted from Paper IV. -/
noncomputable section
namespace Indicios.Fourth

def info (s : ℝ) := ((1+s)*Real.log (1+s) + (1-s)*Real.log (1-s))/2
def slope (s : ℝ) := (Real.log (1+s)-Real.log (1-s))/2
private theorem compare {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (hd : ∀ x ∈ Set.Icc a b, HasDerivAt f (g x) x)
    (hb : ∀ x ∈ Set.Icc a b, 0 ≤ g x ∧ g x ≤ 2) : f a ≤ f b := by
  have hf (x) (hx : x ∈ Set.Icc a b) :
      HasDerivWithinAt (fun z => f z - z) (g x - 1) (Set.Icc a b) x :=
    ((hd x hx).sub (hasDerivAt_id' x)).hasDerivWithinAt
  have hh (x) (hx : x ∈ Set.Icc a b) : ‖g x - 1‖ ≤ 1 := by
    rw [Real.norm_eq_abs,abs_le]
    obtain ⟨u,v⟩ := hb x hx
    constructor <;> linarith
  have h := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le hf hh
    (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab)
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hab),abs_le] at h
  linarith

theorem derivatives {x : ℝ} (h : x ∈ Set.Icc (0:ℝ) (1/5)) :
    HasDerivAt info (slope x) x ∧ HasDerivAt slope (1/(1-x^2)) x := by
  have ha : 0 < 1+x := by linarith [h.1]
  have hb : 0 < 1-x := by linarith [h.2]
  have hc : 0 < 1-x^2 := by nlinarith [h.1,h.2]
  have p := (hasDerivAt_id' x).const_add 1
  have m := (hasDerivAt_id' x).const_sub 1
  have dp := p.log ha.ne'
  have dm := m.log hb.ne'
  constructor
  · have hh := ((p.mul dp).add (m.mul dm)).div_const 2
    convert hh using 1
    unfold slope
    field_simp
    ring
  · have hh := (dp.sub dm).div_const 2
    convert hh using 1
    field_simp
    ring

def cubic (a x : ℝ) := x + a*x^3/3
def quartic (a x : ℝ) := x^2/2 + a*x^4/12

theorem poly_derivs (a x : ℝ) :
    HasDerivAt (cubic a) (1+a*x^2) x ∧ HasDerivAt (quartic a) (cubic a x) x := by
  have dx := hasDerivAt_id' x
  constructor
  · convert dx.add (((dx.pow 3).const_mul a).div_const 3) using 1
    ring
  · convert ((dx.pow 2).div_const 2).add (((dx.pow 4).const_mul a).div_const 12) using 1
    unfold cubic
    ring

theorem cubics {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) (1/5)) :
    cubic 1 x ≤ slope x ∧ slope x ≤ cubic (25/24) x := by
  have hi (t) (ht : t ∈ Set.Icc 0 x) : t ∈ Set.Icc (0:ℝ) (1/5) :=
    ⟨ht.1,ht.2.trans hx.2⟩
  have h (t) (ht : t ∈ Set.Icc (0:ℝ) (1/5)) :
      1+t^2 ≤ 1/(1-t^2) ∧ 1/(1-t^2) ≤ 1+25/24*t^2 ∧ 1+25/24*t^2 ≤ 2 := by
    have h0 : t^2 ≤ 1/25 := by nlinarith [ht.1,ht.2]
    have hp : 0 < 1-t^2 := by linarith
    rw [le_div_iff₀ hp,div_le_iff₀ hp]
    refine ⟨?_,?_,by linarith⟩
    · nlinarith only [sq_nonneg (t^2)]
    · nlinarith only [mul_le_mul_of_nonneg_right h0 (sq_nonneg t)]
  constructor
  · have hh := compare hx.1
      (fun t ht => ((derivatives (hi t ht)).2).sub (poly_derivs 1 t).1)
      (fun t ht => by
        obtain ⟨p,q,r⟩ := h t (hi t ht)
        constructor <;> nlinarith)
    simpa [slope,cubic,sub_nonneg] using hh
  · have hh := compare hx.1
      (fun t ht => ((poly_derivs (25/24) t).1).sub (derivatives (hi t ht)).2)
      (fun t ht => by
        obtain ⟨p,q,r⟩ := h t (hi t ht)
        constructor <;> nlinarith)
    simpa [slope,cubic,sub_nonneg] using hh

theorem quartic_bounds {r t : ℝ} (ht : 0 ≤ t) (htr : t ≤ r) (hr : r ≤ 1/5) :
    quartic 1 r - quartic 1 t ≤ info r - info t ∧ info r ≤ quartic (25/24) r := by
  have aux (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) (1/5)) :
      0 ≤ cubic 1 x ∧ cubic (25/24) x ≤ 2 := by
    have h0 := hx.1
    have h1 := hx.2
    have h3 : x^3 ≤ 1 := pow_le_one₀ h0 (by linarith)
    unfold cubic
    exact ⟨by positivity,by linarith⟩
  constructor
  · have hi (x) (hx : x ∈ Set.Icc t r) : x ∈ Set.Icc (0:ℝ) (1/5) :=
      ⟨ht.trans hx.1,hx.2.trans hr⟩
    have h := compare htr
      (fun x hx => ((derivatives (hi x hx)).1).sub (poly_derivs 1 x).2)
      (fun x hx => by
        obtain ⟨p,q⟩ := cubics (hi x hx)
        obtain ⟨a,b⟩ := aux x (hi x hx)
        constructor <;> linarith)
    linarith
  · have hi (x) (hx : x ∈ Set.Icc 0 r) : x ∈ Set.Icc (0:ℝ) (1/5) :=
      ⟨hx.1,hx.2.trans hr⟩
    have h := compare (ht.trans htr)
      (fun x hx => ((poly_derivs (25/24) x).2).sub (derivatives (hi x hx)).1)
      (fun x hx => by
        obtain ⟨p,q⟩ := cubics (hi x hx)
        obtain ⟨a,b⟩ := aux x (hi x hx)
        constructor <;> linarith)
    simpa [info,quartic,sub_nonneg] using h


def seven (r : ℝ) := (175*r+35*r^3+21*r^5+25*r^7)/256

theorem band_price {t r l y : ℝ} (ht : 0 ≤ t) (h : t ≤ r*y)
    (hl : 0 ≤ l) (hlr : l ≤ r) (hr : r ≤ 1/5) (hy : 0 ≤ y) (hy' : y ≤ 1) :
    r^2 * (1-y^2+l^2*(1-y^4)/6) ≤ 2*(info r - info t) := by
  have h0 := hl.trans hlr
  have htr := h.trans (mul_le_of_le_one_right h0 hy')
  have hb := (quartic_bounds ht htr hr).1
  unfold quartic at hb
  have hh := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hl hlr 2)
    (show 0 ≤ r^2*(1-y^4) from mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (pow_le_one₀ hy hy')))
  linarith only [hh,hb,pow_le_pow_left₀ ht h 2,pow_le_pow_left₀ ht h 4]

end Indicios.Fourth
end


/- Paper VI. The numeric correlation data are verified in the two Python checks. -/
namespace Indicios.Sixth
open Indicios.Fourth

theorem price_upper {t r : ℝ} (hr : 0 < r) (hr' : r ≤ 1/5)
    (ht : (609/1000)*r ≤ t) (htr : t ≤ r) :
    2 * (info r - info t) < 764/1000 * (1-167/1000) * r^2 := by
  have ht0 : 0 ≤ t := le_trans (by positivity) ht
  have hl := (quartic_bounds (show (0:ℝ) ≤ 0 by norm_num) ht0 (htr.trans hr')).1
  have hu := (quartic_bounds ht0 htr hr').2
  have hzero : info 0 = 0 := by simp [info]
  have h2 := pow_le_pow_left₀ (by positivity) ht 2
  have hh : r^2 ≤ 1/25 := by nlinarith
  unfold quartic at hl hu
  linarith only [hl,hu,hzero,h2,show 0 < r^2 by positivity,show 0 ≤ t^4 by positivity,
    mul_le_mul_of_nonneg_right hh (sq_nonneg r)]

theorem seven_lower {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1/5) :
    770/1000 * r^2 < 32/11 * (info r - info (seven r)) := by
  let y : ℝ := 6836/10000+141/1000*r^2
  have h2 : r^2 ≤ 1/25 := by nlinarith
  have h3 := mul_le_mul_of_nonneg_right h2 (show 0 ≤ r^3 by positivity)
  have h5 := mul_le_mul_of_nonneg_right h2 (show 0 ≤ r^5 by positivity)
  have hs : seven r ≤ r*y := by
    unfold seven y
    linarith only [hr,h3,h5,show 0 < r^3 by positivity]
  have py : 0 ≤ y := by unfold y; positivity
  have hy : y ≤ 69/100 := by unfold y; linarith
  have h := band_price (show 0 ≤ seven r by unfold seven; positivity) hs
    hr.le (le_refl r) hr' py (hy.trans (by norm_num))
  have hy4 := pow_le_pow_left₀ py hy 4
  have hy2 : y^2 ≤ (6836/10000)^2+195/1000*r^2 := by
    unfold y
    linarith only [sq_nonneg r,mul_le_mul_of_nonneg_right h2 (sq_nonneg r)]
  have hp : 770/1000 * (11/16) < 1-y^2+r^2*(1-y^4)/6 := by
    linarith only [hy2,h2,mul_le_mul_of_nonneg_left hy4 (sq_nonneg r)]
  linarith only [h,mul_lt_mul_of_pos_left hp (show 0 < r^2 by positivity)]


theorem separation {m t r : ℝ} (hr : 0 < r) (hr' : r ≤ 1/5)
    (ht : 609/1000*r ≤ t) (htr : t ≤ r) (hm : m ≤ 167/1000) :
    2*(info r - info t)/(1-m) < 764/1000 * r^2 ∧
    770/1000 * r^2 < 32/11 * (info r - info (seven r)) := by
  refine ⟨?_,seven_lower hr hr'⟩
  rw [div_lt_iff₀ (show 0 < 1-m by linarith)]
  linarith only [price_upper hr hr' ht htr,mul_le_mul_of_nonneg_right hm (sq_nonneg r)]

end Indicios.Sixth
#print axioms Indicios.Sixth.separation

noncomputable section
namespace Indicios.Sixth
open Indicios.Fourth

def diag : ℝ := -1370020/8388608
def res : ℝ := 1359468/8388608
def nres : ℝ := -1370084/8388608
def matchMean : ℝ := 1370084/8388608
def mass : ℝ := diag^2 + 11 * res^2 + 11 * nres^2

theorem exact_coefficient :
    (1-mass^2)/(1-matchMean) =
      12168761462251888196801791/16183614500398532130766848 ∧
    (1-mass^2)/(1-matchMean) < 752/1000 ∧
    (752:ℝ)/1000 < 34911/45056 ∧
    |diag| ≤ matchMean ∧ |res| ≤ matchMean ∧ |nres| = matchMean := by
  norm_num [mass,diag,res,nres,matchMean,abs_of_neg,abs_of_pos]

theorem certified_comparison {r t : ℝ} (hr : 0 < r) (hr' : r ≤ 1/5)
    (ht : mass*r ≤ t) (hu : t ≤ r) :
    2*(info r - info t)/(1-matchMean) < 764/1000 * r^2 ∧
    770/1000 * r^2 < 32/11 * (info r - info (seven r)) := by
  have h : 609/1000 ≤ mass := by norm_num [mass,diag,res,nres]
  exact separation hr hr' ((mul_le_mul_of_nonneg_right h hr.le).trans ht) hu
    (by norm_num [matchMean])

/-- Bound the sixth-moment residual after removing the linear term. -/
theorem residual {s t : ℝ} (h : 4*t ≤ 3*s + s^2) :
    15 - 30*s + 16*t - (3-2*s)^2 ≤ 3*(2-2*s) := by
  linarith


theorem combine {s z x y : ℝ} (hz : 0 ≤ z) (hu : z ≤ 1) (hs : s ≤ 1)
    (he : z*(2-2*s) = x-y)
    (hx : x^2 ≤ (1-z^2)*(2-2*s)) (hy : y^2 ≤ 3*(1-z^2)*(2-2*s)) :
    z^2*(1-s) ≤ (2+Real.sqrt 3)*(1-z^2) := by
  let v := 2-2*s
  let a := (1-z^2)*v
  have h0 : 0 ≤ 1-z^2 := by nlinarith
  have h1 : 0 ≤ v := by unfold v; linarith
  have h2 : 0 ≤ a := mul_nonneg h0 h1
  have h3 : 0 ≤ z*v := mul_nonneg hz h1
  have hh : z*v ≤ (1+Real.sqrt 3)*Real.sqrt a := by
    have hx' : x ≤ Real.sqrt a := by nlinarith [Real.sq_sqrt h2, Real.sqrt_nonneg a,
      show x^2 ≤ a from hx]
    have hy' : -y ≤ Real.sqrt (3*a) := by
      have ha : 0 ≤ 3*a := by positivity
      have he' : y^2 ≤ 3*a := by unfold a v; linarith
      nlinarith [Real.sq_sqrt ha, Real.sqrt_nonneg (3*a)]
    rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 3)] at hy'
    have he' : z*v = x-y := he
    linarith
  have hh2 := pow_le_pow_left₀ h3 hh 2
  rw [mul_pow, mul_pow, Real.sq_sqrt h2] at hh2
  have ht : (1+Real.sqrt 3)^2 = 2*(2+Real.sqrt 3) := by
    linarith only [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]
  rw [ht] at hh2
  rcases h1.eq_or_lt with heq|hp
  · have : s=1 := by unfold v at heq; linarith
    rw [this, sub_self,mul_zero]
    positivity
  · apply le_of_mul_le_mul_right _ hp
    unfold a at hh2
    unfold v at hh2 ⊢
    linarith only [hh2]

def base : ℝ := (3 + Real.sqrt 3)/6
def universal : ℝ := (4 - Real.sqrt 3)/6

theorem row_lower {z s p : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1)
    (hmoment : z^2*(1-s) ≤ (2+Real.sqrt 3)*(1-z^2))
    (hp : s*z^3 ≤ p) (hp0 : 0 ≤ p) :
    universal*(1-p) ≤ 1-(z^2)^2 := by
  have rt := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  have hb : 1-base^2 = universal := by unfold base universal; linarith only [rt]
  have hu : 0 ≤ universal := by unfold universal; nlinarith [Real.sqrt_nonneg (3:ℝ)]
  rcases le_total (z^2) base with he|he
  · have hh := pow_le_pow_left₀ (sq_nonneg z) he 2
    linarith only [hh,hb,mul_nonneg hp0 hu]
  · have h : (1+ (2+Real.sqrt 3))*universal = 1+base := by
      unfold base universal
      linarith only [rt]
    have h0 : 0 ≤ z - base := by nlinarith
    have h1 := mul_nonneg (mul_nonneg (sub_nonneg.mpr hz') h0) (sub_nonneg.mpr he)
    have h2 : 1-p ≤ 1-z^3+(2+Real.sqrt 3)*z*(1-z^2) := by
      linarith only [hp,mul_le_mul_of_nonneg_right hmoment hz]
    have h3 := congrArg (fun t : ℝ => t*(z-z^3)) h
    dsimp at h3
    have h4 := congrArg (fun t : ℝ => t*z) hb
    dsimp at h4
    linarith only [h1,h3,hb,h4,mul_le_mul_of_nonneg_left h2 hu]

end Indicios.Sixth
end
#print axioms Indicios.Sixth.exact_coefficient
#print axioms Indicios.Sixth.certified_comparison
#print axioms Indicios.Sixth.row_lower
#print axioms Indicios.Sixth.combine

namespace Indicios.Sixth

/-- Conditional on the two correlation magnitudes and their multiplicities. -/
theorem smaller_coefficient :
    (1-(((13:ℝ)*6656^2 + 2*6648^2) / 32768^2)^2)/(1-6656/32768) =
      14477489239125/18691697672192 ∧
    (14477489239125:ℝ)/18691697672192 < 34911/45056 := by
  norm_num

/-- The spectral bounds yield a dimension-independent comparison. -/
theorem spectral_squeeze {r w t : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hw : 0 ≤ w) (hw' : w ≤ 1) (ht : w*r ≤ t)
    (ht' : t ≤ w*r+(1-w)*r^2) :
    (1-r)*r^2*(1-w^2) ≤ r^2-t^2 ∧ r^2-t^2 ≤ r^2*(1-w^2) := by
  have h0 : 0 ≤ t := le_trans (mul_nonneg hw hr) ht
  have h1 : (1-r)*r*(1-w) ≤ r-t := by linarith only [ht']
  have h2 : r*(1+w) ≤ r+t := by linarith only [ht]
  have h3 : 0 ≤ (1-r)*r*(1-w) :=
    mul_nonneg (mul_nonneg (sub_nonneg.mpr hr') hr) (sub_nonneg.mpr hw')
  constructor
  · linarith only [mul_le_mul h1 h2 (by positivity) (le_trans h3 h1)]
  · linarith only [pow_le_pow_left₀ (mul_nonneg hw hr) ht 2]

end Indicios.Sixth
#print axioms Indicios.Sixth.smaller_coefficient
#print axioms Indicios.Sixth.spectral_squeeze
