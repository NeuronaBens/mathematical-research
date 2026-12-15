import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Indicios.Fourth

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

theorem coefficient7 :
    (1 - ((175:ℝ)/256)^2) / (1 - 5/16) = 34911/45056 := by norm_num

end Indicios.Fourth

#print axioms Indicios.Fourth.bijective7
#print axioms Indicios.Fourth.coefficient7

noncomputable section
namespace Indicios.Fourth

def info (s : ℝ) := ((1+s)*Real.log (1+s) + (1-s)*Real.log (1-s))/2
def slope (s : ℝ) := (Real.log (1+s)-Real.log (1-s))/2
def mux (r : ℝ) := (r+r^2)/2
def maj (r : ℝ) := (3*r+r^3)/4
def bound (r w u : ℝ) := w*r + (1-u)*r^2 + (u-w)*r^3

theorem tangent_atom {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    a * Real.log a + (1+Real.log a)*(b-a) ≤ b*Real.log b := by
  have h := Real.log_le_sub_one_of_pos (div_pos ha hb)
  rw [Real.log_div ha.ne' hb.ne', show a/b-1=(a-b)/b by rw [sub_div,div_self hb.ne']] at h
  have hh := (le_div_iff₀ hb).mp h
  nlinarith only [hh]

theorem tangent {x y : ℝ} (hx : 0 ≤ x) (hx' : x < 1) (hy : 0 ≤ y) (hy' : y < 1) :
    info x + slope x*(y-x) ≤ info y := by
  have h1 := tangent_atom (show 0 < 1+x by linarith) (show 0 < 1+y by linarith)
  have h2 := tangent_atom (show 0 < 1-x by linarith) (show 0 < 1-y by linarith)
  unfold info slope
  linarith only [h1,h2]

theorem slope_pos {x : ℝ} (hx : 0 ≤ x) (hx' : x < 1) : 0 ≤ slope x :=
  div_nonneg (sub_nonneg.mpr (Real.log_le_log (by linarith) (by linarith))) (by norm_num)

def price (r t y : ℝ) := info r - (info t + slope t*(y-t))

theorem row_interpolation {r t w u m c : ℝ}
    (hr : 0 ≤ r) (hr' : r < 1) (ht : 0 ≤ t) (ht' : t < 1)
    (hw : 0 ≤ w) (hu : w ≤ u) (hu' : u ≤ 1)
    (hm : 2*w ≤ 3*m) (hm' : 6*w-2*u-1 ≤ 3*m)
    (hb : t ≤ bound r w u)
    (hc : 0 ≤ c) (hp : c ≤ 2*(info r-info (r^2)))
    (hx : c ≤ 3*(info r-info (mux r))) (hy : c ≤ 4*(info r-info (maj r))) :
    c*(1-m)/2 ≤ info r-info t := by
  have hr2 : r^2 ≤ r := by nlinarith
  have hr3 : r^3 ≤ r^2 := by nlinarith [mul_le_mul_of_nonneg_left hr2 hr]
  have h0 : c/2 ≤ price r t (r^2) := by
    unfold price
    linarith only [hp,tangent ht ht' (sq_nonneg r) (hr2.trans_lt hr')]
  have h1 : c/3 ≤ price r t (mux r) := by
    have p : 0 ≤ mux r := by unfold mux; positivity
    have q : mux r < 1 := by unfold mux; linarith
    unfold price
    linarith only [hx,tangent ht ht' p q]
  have h2 : c/4 ≤ price r t (maj r) := by
    have p : 0 ≤ maj r := by unfold maj; positivity
    have q : maj r < 1 := by unfold maj; linarith
    unfold price
    linarith only [hy,tangent ht ht' p q]
  have h3 : 0 ≤ price r t r := sub_nonneg.mpr (tangent ht ht' hr hr')
  have useBound (v : ℝ) (h : v ≤ u) : price r t (bound r w v) ≤ info r-info t := by
    have hv : t ≤ bound r w v := by
      unfold bound at *
      nlinarith only [hb,mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hr3)]
    unfold price
    exact sub_le_sub_left (le_add_of_nonneg_right
      (mul_nonneg (slope_pos ht ht') (sub_nonneg.mpr hv))) _
  by_cases e : w ≤ 1/2
  · apply le_trans _ (useBound w hu)
    have he : price r t (bound r w w) =
        (1-2*w)*price r t (r^2) + (2*w)*price r t (mux r) := by
      unfold price bound mux; ring
    rw [he]
    refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left h0 (by linarith : 0 ≤ 1-2*w))
      (mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2*w)))
    nlinarith only [mul_le_mul_of_nonneg_left hm hc]
  by_cases f : 2*w-1/2 ≤ u
  · apply le_trans _ (useBound _ f)
    have he : price r t (bound r w (2*w-1/2)) =
        (3-4*w)*price r t (mux r) + (4*w-2)*price r t (maj r) := by
      unfold price bound mux maj; ring
    rw [he]
    refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ 3-4*w))
      (mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ 4*w-2)))
    nlinarith only [mul_le_mul_of_nonneg_left hm hc]
  · apply le_trans _ (useBound u le_rfl)
    have he : price r t (bound r w u) = (2-2*u)*price r t (mux r) +
        (4*u-4*w)*price r t (maj r) + (4*w-2*u-1)*price r t r := by
      unfold price bound mux maj; ring
    rw [he]
    refine le_trans ?_ (add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ 2-2*u))
      (mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ 4*u-4*w)))
      (mul_le_mul_of_nonneg_left h3 (by linarith : 0 ≤ 4*w-2*u-1)))
    nlinarith only [mul_le_mul_of_nonneg_left hm' hc]

end Indicios.Fourth
end

#print axioms Indicios.Fourth.row_interpolation

noncomputable section
namespace Indicios.Fourth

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

theorem seven_price {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1/5) :
    32/11 * (info r - info (seven r)) ≤ 34911/45056 * r^2 := by
  have h1 : r ≤ 1 := by linarith
  have hp (n : ℕ) : r^(n+1) ≤ r := by
    rw [pow_succ]
    exact mul_le_of_le_one_left hr (pow_le_one₀ hr h1)
  have hl : 0 ≤ seven r := by unfold seven; positivity
  have hu : seven r ≤ r := by
    unfold seven
    have h3 := hp 2
    have h5 := hp 4
    have h7 := hp 6
    norm_num at h3 h5 h7
    linarith
  have hlow := (quartic_bounds (show 0 ≤ (0:ℝ) by norm_num) hl (hu.trans hr')).1
  have hhigh := (quartic_bounds hl hu hr').2
  have hsq : ((175*r + 35*r^3)/256)^2 ≤ (seven r)^2 := by
    apply pow_le_pow_left₀ (by positivity) _ 2
    unfold seven
    linarith only [show 0 ≤ r^5 by positivity,show 0 ≤ r^7 by positivity]
  have hzero : info 0 = 0 := by simp [info]
  unfold quartic at hlow hhigh
  linarith only [hzero,hlow,hhigh,hsq,show 0 ≤ seven r ^ 4 by positivity,
    show 0 ≤ r^4 by positivity,show 0 ≤ r^6 by positivity]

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

#print axioms Indicios.Fourth.quartic_bounds
#print axioms Indicios.Fourth.seven_price
#print axioms Indicios.Fourth.band_price
