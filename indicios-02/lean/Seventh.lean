import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
namespace Indicios.Seventh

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


def up1 (x : ℝ) := x + x^3/3 + 5*x^5/24
def up2 (x : ℝ) := x^2/2 + x^4/12 + 5*x^6/144

theorem up_derivs (x : ℝ) :
    HasDerivAt up1 (1+x^2+25*x^4/24) x ∧ HasDerivAt up2 (up1 x) x := by
  have dx := hasDerivAt_id' x
  constructor
  · convert (dx.add ((dx.pow 3).div_const 3)).add
      (((dx.pow 5).const_mul 5).div_const 24) using 1
    ring
  · convert (((dx.pow 2).div_const 2).add ((dx.pow 4).div_const 12)).add
      (((dx.pow 6).const_mul 5).div_const 144) using 1
    unfold up1
    ring

theorem slope_upper {r : ℝ} (hr : r ∈ Set.Icc (0:ℝ) (1/5)) : slope r ≤ up1 r := by
  have hi (x) (hx : x ∈ Set.Icc 0 r) : x ∈ Set.Icc (0:ℝ) (1/5) :=
    ⟨hx.1,hx.2.trans hr.2⟩
  have h := compare hr.1
    (fun x hx => ((up_derivs x).1).sub (derivatives (hi x hx)).2)
    (fun x hx => by
      obtain ⟨a,b⟩ := hi x hx
      have hh : x^2 ≤ 1/25 := by nlinarith
      have hp : 0 < 1-x^2 := by linarith
      constructor
      · rw [sub_nonneg,div_le_iff₀ hp]
        linarith only [mul_le_mul_of_nonneg_right hh (show 0 ≤ x^4 by positivity)]
      · have hh2 := pow_le_pow_left₀ (sq_nonneg x) hh 2
        linarith only [hh,hh2,show 0 ≤ 1/(1-x^2) by positivity])
  simpa [up1,slope,sub_nonneg] using h

theorem info_upper {r : ℝ} (hr : r ∈ Set.Icc (0:ℝ) (1/5)) : info r ≤ up2 r := by
  have hi (x) (hx : x ∈ Set.Icc 0 r) : x ∈ Set.Icc (0:ℝ) (1/5) :=
    ⟨hx.1,hx.2.trans hr.2⟩
  have h := compare hr.1
    (fun x hx => ((up_derivs x).2).sub (derivatives (hi x hx)).1)
    (fun x hx => by
      refine ⟨sub_nonneg.mpr (slope_upper (hi x hx)),?_⟩
      have h1 := (cubics (hi x hx)).1
      obtain ⟨a,b⟩ := hi x hx
      have h5 : x^5 ≤ 1 := pow_le_one₀ a (by linarith)
      unfold up1
      unfold cubic at h1
      linarith)
  simpa [up2,info,sub_nonneg] using h
theorem seven_price {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1/5) :
    32/11 * (info r - info (seven r)) ≤ (34911/45056-3/40*r^2) * r^2 := by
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
  have hhigh := info_upper ⟨hr,hr'⟩
  have hsq : ((175*r + 35*r^3)/256)^2 ≤ (seven r)^2 := by
    apply pow_le_pow_left₀ (by positivity) _ 2
    unfold seven
    linarith only [show 0 ≤ r^5 by positivity,show 0 ≤ r^7 by positivity]
  have hzero : info 0 = 0 := by simp [info]
  have hp4 := pow_le_pow_left₀ (show (0:ℝ) ≤ 175*r/256 by positivity) (show 175*r/256 ≤ seven r by unfold seven; linarith [show 0 ≤ 35*r^3+21*r^5+25*r^7 by positivity]) 4
  have hp6 : r^6 ≤ r^4/25 := by
    have hh : r^2 ≤ 1/25 := by nlinarith
    linarith only [mul_le_mul_of_nonneg_right hh (show 0 ≤ r^4 by positivity)]
  unfold quartic at hlow
  unfold up2 at hhigh
  linarith only [hzero,hlow,hhigh,hsq,hp4,hp6,show 0 ≤ seven r ^ 4 by positivity,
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


theorem quadratic_pos {a b g r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1/5)
    (hb : 0 ≤ b) (he : 0 < 25*a-5*b+g)
    (hv : 5*b < 2*g → b^2 < 4*a*g) :
    0 < a-b*r+g*r^2 := by
  by_cases h : 5*b < 2*g
  · have hg : 0 < 4*g := by linarith
    apply pos_of_mul_pos_right _ hg.le
    linarith only [hv h,sq_nonneg (2*g*r-b)]
  · have hh : 0 ≤ b-g*(r+1/5) := by
      by_cases hg : 0 ≤ g
      · nlinarith
      · nlinarith
    linarith only [he,mul_nonneg hh (sub_nonneg.mpr hr')]

def Y (w z v u x : ℝ) := w+z*x+v*x^2+u*x^4

theorem envelope {w z v u r : ℝ} (hw : 0 ≤ w) (hz : 0 ≤ z)
    (hv : 0 ≤ v) (hu : 0 ≤ u) (hr : 0 ≤ r) (hr' : r ≤ 1/5) :
    Y w z v u r ^ 2 ≤ w^2+2*w*z*r+
      25*(Y w z v u (1/5)^2-w^2-2*w*z/5)*r^2 := by
  have h2 := pow_le_pow_left₀ hr hr' 2
  have h3 := pow_le_pow_left₀ hr hr' 3
  have l : z+v*r+u*r^3 ≤ z+v*(1/5)+u*(1/5)^3 := by
    linarith only [mul_le_mul_of_nonneg_left hr' hv,mul_le_mul_of_nonneg_left h3 hu]
  have h := pow_le_pow_left₀ (by positivity) l 2
  have h' := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 2*w*u by positivity)
  unfold Y
  linarith only [mul_le_mul_of_nonneg_right (add_le_add h h') (sq_nonneg r)]

theorem row_comparison {w z v u m t r : ℝ} (hw : 0 ≤ w) (hz : 0 ≤ z)
    (hv : 0 ≤ v) (hu : 0 ≤ u) (hm : m ≤ 1) (hr : 0 < r) (hr' : r ≤ 1/5)
    (ht : 0 ≤ t) (ht' : t ≤ r*Y w z v u r)
    (hy : Y w z v u (1/5) ≤ 1)
    (hc : (34911/45056-3/40*r^2)*(1-m) <
      1-w^2-2*w*z*r+((1-Y w z v u (1/5)^4)/6 -
        25*(Y w z v u (1/5)^2-w^2-2*w*z/5))*r^2) :
    (32/11 * (info r - info (seven r)))*(1-m) < 2*(info r-info t) := by
  have le : Y w z v u r ≤ Y w z v u (1/5) := by
    unfold Y
    linarith only [mul_le_mul_of_nonneg_left hr' hz,
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le hr' 2) hv,
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le hr' 4) hu]
  have py : 0 ≤ Y w z v u r := by unfold Y; positivity
  have h := band_price ht ht' hr.le (le_refl r) hr' py (le.trans hy)
  have h4 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ py le 4) (sq_nonneg r)
  have hp : (34911/45056-3/40*r^2)*(1-m) <
      1-Y w z v u r^2+r^2*(1-Y w z v u r^4)/6 := by
    linarith only [hc,h4,envelope hw hz hv hu hr.le hr']
  have h7 := mul_le_mul_of_nonneg_right (seven_price hr.le hr') (sub_nonneg.mpr hm)
  linarith only [h7,h,mul_lt_mul_of_pos_left hp (show 0 < r^2 by positivity)]


/-- The direction and the tail at the end of one base lap. -/
def lap (B : ℕ) (back : Bool) (y : ℕ) : Bool × ℕ :=
  if back then (if y = 0 then (false,0) else (true,y-1))
  else (if y+1 = B then (true,y) else (false,y+1))

def label (B : ℕ) (back : Bool) (y : ℕ) : ℕ := if back then 2*B-1-y else y
def decode (B j : ℕ) : Bool × ℕ := if j < B then (false,j) else (true,2*B-1-j)

theorem two_tracks {B y : ℕ} (back : Bool) (hy : y < B) :
    let u := lap B back y
    let j := label B back y
    j < 2*B ∧ decode B j = (back,y) ∧ u.2 < B ∧
    label B u.1 u.2 = (if j+1 = 2*B then 0 else j+1) := by
  cases back <;> simp [lap,label,decode] <;> split_ifs <;> simp_all <;> omega

theorem all_labels {B j : ℕ} (h : j < 2*B) :
    (decode B j).2 < B ∧ label B (decode B j).1 (decode B j).2 = j := by
  unfold decode
  split <;> simp [label] <;> omega

def w15 : ℝ := (13*6656^2+2*6648^2)/32768^2
def lift15 (e c : ℝ) : ℝ :=
  (15*(1-(w15-41/100*e)^2+25/1440000)+c)/(15*(1-13/64-e))

theorem gap15 : lift15 (1/8192) 0 < 77477/100000 ∧
    lift15 (1/16384) (25/24*8/8192) < 77477/100000 ∧
    (77480:ℝ)/100000 < 16/11*(1-(175/256+141/1000/10000)^2) := by
  norm_num [lift15,w15]

def delta23 : ℝ := 12/8388608
def lo23 : ℝ := 609/1000-20*delta23
def ratio23 (s : ℝ) : ℝ :=
  (1-lo23^2+25/24*8*4/8388608/23+(25/144-lo23^4/6)*s) /
  (1-16333/100000-2*delta23)

theorem gap23 : ratio23 0 < 752/1000 ∧ ratio23 (1/25) < 760/1000 := by
  norm_num [ratio23,lo23,delta23]

/-- The quantitative part of the clock construction for the 23-bit seed.
A and B bound the normalized numerator and twice the distance of the seed.
X and Y' are the corresponding quantities after adding a clock. -/
theorem clock_gap {N b m A B X Y' : ℝ} (hN : 8192 ≤ N)
    (hm : N/24 ≤ m) (hb : b + 1 + 184/N ≤ N/256)
    (hB : 23*(1-167/1000) ≤ B) (hA : A ≤ 764/1000*B)
    (hX : X ≤ m*A+(b+1+184/N)*25/24) (hY : m*B-2/N ≤ Y') :
    0 < Y' ∧ X/Y' < 770/1000 := by
  have hp : 0 < N := by linarith
  have hn : 2/N ≤ 1 := by rw [div_le_iff₀ hp]; linarith
  have h0 : 0 ≤ m := by linarith
  have h1 := mul_le_mul_of_nonneg_left hB h0
  have h2 := mul_le_mul_of_nonneg_left hA h0
  have h3 : 0 < Y' := by linarith only [hN,hn,hY,hm,h1]
  exact ⟨h3,(div_lt_iff₀ h3).mpr (by linarith only [hN,hn,hX,hY,hm,hb,h1,h2])⟩

def conferenceVote (x m : Nat) : Nat :=
  let y := x ^^^ m
  let n := y%2 + y/2%2 + y/4%2 + y/8%2 + y/16%2 + y/32%2 + y/64%2 + y/128%2
  if n ≥ 4 then 1 else 0

def voteWithout (x i m : Nat) : Nat :=
  conferenceVote (x - ((x / 2^i)%2)*2^i) m

def confWord (x : Nat) : Nat :=
  1*voteWithout x 0 0 +
  2*voteWithout x 1 209 +
  4*voteWithout x 2 163 +
  8*voteWithout x 3 71 +
  16*voteWithout x 4 141 +
  32*voteWithout x 5 27 +
  64*voteWithout x 6 53 +
  128*voteWithout x 7 105

set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
theorem verify8 :
    ∀ i : Fin 256, confWord i.val < 256 ∧ confWord (confWord i.val) = 255-i.val := by
  decide +kernel

theorem injective8 : Function.Injective (fun i : Fin 256 => confWord i.val) := by
  intro x y h
  have hx := (verify8 x).2
  have hy := (verify8 y).2
  change confWord x.val = confWord y.val at h
  rw [h, hy] at hx
  apply Fin.ext
  omega

end Indicios.Seventh
end
#print axioms Indicios.Seventh.seven_price
#print axioms Indicios.Seventh.quadratic_pos
#print axioms Indicios.Seventh.row_comparison
#print axioms Indicios.Seventh.clock_gap
#print axioms Indicios.Seventh.injective8
#print axioms Indicios.Seventh.two_tracks
#print axioms Indicios.Seventh.all_labels
#print axioms Indicios.Seventh.gap15
#print axioms Indicios.Seventh.gap23
