import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/- Algebraic part of the bound by signed first moments.
   No probability statements are assumed except the scalar consequence
   of the conditional Stein inequality, listed explicitly in row_bound.
   The elementary derivative comparison is adapted from Seventh.lean. -/
noncomputable section
namespace Indicios.SharpRow

set_option maxHeartbeats 2500000
set_option maxRecDepth 5500

def U (x : ℝ) := x/2 + 3/8*x^3 + 5/48*x^5 + 1/48*x^7
def V (x : ℝ) := 2/3*x^2 + 4/15*x^4 + 2/35*x^6 + 1/105*x^8
def D (a x : ℝ) := U x - a * V x
def slope (a x : ℝ) := 1/2 + 9/8*x^2 + 25/48*x^4 + 7/48*x^6 -
  a*(4/3*x + 16/15*x^3 + 12/35*x^5 + 8/105*x^7)

private theorem compare {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (hd : ∀ x ∈ Set.Icc a b, HasDerivAt f (g x) x)
    (hb : ∀ x ∈ Set.Icc a b, 0 ≤ g x ∧ g x ≤ 4) : f a ≤ f b := by
  have hf (x) (hx : x ∈ Set.Icc a b) :
      HasDerivWithinAt (fun z => f z - 2*z) (g x - 2) (Set.Icc a b) x :=
    by simpa using ((hd x hx).sub ((hasDerivAt_id' x).const_mul 2)).hasDerivWithinAt
  have hh (x) (hx : x ∈ Set.Icc a b) : ‖g x - 2‖ ≤ 2 := by
    rw [Real.norm_eq_abs,abs_le]
    obtain ⟨u,v⟩ := hb x hx
    constructor <;> linarith
  have h := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le hf hh
    (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab)
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hab),abs_le] at h
  linarith


private theorem derivatives (a x : ℝ) : HasDerivAt (D a) (slope a x) x := by
  have h := hasDerivAt_id' x
  have u := ((((h.div_const 2).add ((h.pow 3).const_mul (3/8))).add
    ((h.pow 5).const_mul (5/48))).add ((h.pow 7).const_mul (1/48)))
  have v := (((((h.pow 2).const_mul (2/3)).add ((h.pow 4).const_mul (4/15))).add
    ((h.pow 6).const_mul (2/35))).add ((h.pow 8).const_mul (1/105)))
  convert u.sub (v.const_mul a) using 1
  unfold slope
  ring

theorem D_mono {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 798/1000) :
    MonotoneOn (D a) (Set.Icc (0:ℝ) 1) := by
  intro l hl r hr hlr
  refine compare hlr (fun x _ => derivatives a x) ?_
  intro x hx
  have x0 := hl.1.trans hx.1
  have x1 := hx.2.trans hr.2
  have y0 : 0 ≤ 1-x := by linarith
  have v0 : 0 ≤ 4/3*x + 16/15*x^3 + 12/35*x^5 + 8/105*x^7 := by positivity
  unfold slope
  constructor
  · have h : 0 ≤ 631/15000*x^7*(1-x)^0 +
    373/750*x^6*(1-x)^1 +
    19717/10000*x^5*(1-x)^2 +
    137581/30000*x^4*(1-x)^3 +
    31569/5000*x^3*(1-x)^4 +
    5241/1000*x^2*(1-x)^5 +
    609/250*x^1*(1-x)^6 +
    1/2*x^0*(1-x)^7 := by positivity
    linarith only [h,mul_le_mul_of_nonneg_right ha' v0]
  · linarith only [mul_nonneg ha v0,pow_le_one₀ x0 x1 (n:=2),
      pow_le_one₀ x0 x1 (n:=4),pow_le_one₀ x0 x1 (n:=6)]

def H (z : ℝ) := 1 - 31/25*(1-z)
def G (a z x : ℝ) := z^2*(1-a^4)*(1-(1-z)/1000) - D a x * (z+a)*(z^2+a^2)

private theorem endpoint {z : ℝ} (hz : 79/100 ≤ z) (hz' : z < 1) :
    0 < G (798/1000) z (H z) := by
  let u := z - 79/100
  let v := 1-z
  have hu : 0 ≤ u := by unfold u; linarith
  have hv : 0 < v := by unfold v; linarith
  have h : 0 < v * (3934489997759/187500000000000*u^10*v^0 +
    24947748750661871/117187500000000000*u^9*v^1 +
    368244092421798306531/390625000000000000000*u^8*v^2 +
    147476689811715631156259/61035156250000000000000*u^7*v^3 +
    2432943052814894059526408651/610351562500000000000000000*u^6*v^4 +
    13528929924892030640537399611821/3051757812500000000000000000000*u^5*v^5 +
    25713018892070141379037071985473823/7629394531250000000000000000000000*u^4*v^6 +
    257809541276556370795644327365389223/149011611938476562500000000000000000*u^3*v^7 +
    1368019510435795107974406788986826469/2384185791015625000000000000000000000*u^2*v^8 +
    396620749201017586937001912621666151/3576278686523437500000000000000000000*u^1*v^9 +
    529207265351893582714585808533783/55879354476928710937500000000000000*u^0*v^10) := by positivity
  unfold u v at h
  unfold G D U V H
  linarith only [h]

private theorem G_pos {a z : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 798/1000)
    (hz : 79/100 ≤ z) (hz' : z < 1) : 0 < G a z (H z) := by
  let x := H z
  let b : ℝ := 798/1000
  have hx : 0 ≤ x := by unfold x H; linarith
  have hx' : x ≤ 1 := by unfold x H; linarith
  have z0 : 0 ≤ z := by linarith
  have ub (n : ℕ) : x^n ≤ 1 := pow_le_one₀ hx hx'
  have uv : 0 ≤ U x - V x := by
    have hh : 0 ≤ 840 - 280*x + 350*x^2 - 98*x^3 + 77*x^4 - 19*x^5 + 16*x^6 := by
      linarith only [hx',ub 3,ub 5,sq_nonneg x,pow_nonneg hx 4,pow_nonneg hx 6]
    unfold U V
    linarith only [mul_nonneg (mul_nonneg hx (sub_nonneg.mpr hx')) hh]
  have v0 : 0 ≤ V x := by unfold V; positivity
  have v1 : V x ≤ x^2 := by
    unfold V
    linarith only [mul_le_mul_of_nonneg_left (ub 2) (sq_nonneg x),
      mul_le_mul_of_nonneg_left (ub 4) (sq_nonneg x),
      mul_le_mul_of_nonneg_left (ub 6) (sq_nonneg x)]
  have v2 : x^2 ≤ z^2*(1-(1-z)/1000) := by
    have h := mul_nonneg (sub_nonneg.mpr hz'.le) (show
      0 ≤ (6/25)*(z+x) - z^2/1000 by linarith [pow_le_one₀ z0 hz'.le (n:=2)])
    unfold x H at *
    linarith only [h]
  have l1 : 0 ≤ U x-z*V x := by linarith only [uv,mul_nonneg (sub_nonneg.mpr hz'.le) v0]
  have q : a ≤ b := ha'
  have l2 : 0 ≤ b*z^2+b^2*z+b^3-(a*z^2+a^2*z+a^3) := by
    linarith only [mul_le_mul_of_nonneg_right q (sq_nonneg z),
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha q 2) z0,pow_le_pow_left₀ ha q 3]
  have tu := mul_nonneg l1 l2
  have tv := mul_nonneg (sub_nonneg.mpr (v1.trans v2))
    (sub_nonneg.mpr (pow_le_pow_left₀ ha q 4))
  have he : 0 < G b z x := endpoint hz hz'
  change 0 < G a z x
  unfold G D at he ⊢
  convert add_pos_of_pos_of_nonneg he (add_nonneg tu tv) using 1
  ring

private theorem tangent {a z m p : ℝ} (ha : 7978/10000 ≤ a) (ha' : a ≤ 798/1000)
    (hz : a < z) (hz' : z ≤ 1) (hm : 0 ≤ m)
    (hp : z^3*m^3 ≤ p) (hp' : p ≤ z^3)
    (hr : (1-a^4)*(1-(1-z)/1000)*p ≤ z^4-a^4) : m ≤ H z := by
  have h0 : 0 ≤ a := by linarith
  have z0 : 0 < z := by linarith
  have h1 : 0 < 1-a^4 := by linarith [pow_le_pow_left₀ h0 ha' 4]
  have h2 : 0 ≤ (1+3*a^4)-(3721/1000)*(1-a^4) := by
    linarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 7978/10000) ha 4]
  have h3 : 0 ≤ 1-z := sub_nonneg.mpr hz'
  have h4 := mul_le_mul_of_nonneg_left hp h1.le
  have h5 := mul_le_mul_of_nonneg_left hp' (mul_nonneg h1.le h3)
  have h6 := mul_nonneg (mul_nonneg (pow_nonneg z0.le 3) h3) h2
  have h7 : 0 ≤ (1-z)^2*a^4*(3*z^2+2*z+1) := by positivity
  have h8 : 0 ≤ (1-a^4)*z^3*((m-1)^2*(m+2)) := by
    positivity
  apply le_of_mul_le_mul_left _ (show 0 < (1-a^4)*z^3 by positivity)
  unfold H
  linarith only [hr,h4,h5,h6,h7,h8]

/-- Conditional row inequality. z is the norm of the correlation vector,
p is its cubic mass and m is the largest normalized magnitude. -/
theorem row_bound {a z m p : ℝ} (ha : 7978/10000 ≤ a) (ha' : a ≤ 798/1000)
    (hz : 0 ≤ z) (hz' : z ≤ 1) (hm : 0 ≤ m) (hm' : m ≤ 1)
    (hp : z^3*m^3 ≤ p) (hp' : p ≤ z^3)
    (stein : z^2*(z-a) ≤ p*D a m) :
    (1-a^4)*p*(1-z)/1000 ≤ 1-z^4-(1-a^4)*(1-p) := by
  have h0 : 0 ≤ a := by linarith
  have h1 : 0 < 1-a^4 := by linarith [pow_le_pow_left₀ h0 ha' 4]
  have hp0 : 0 ≤ p := le_trans (by positivity) hp
  rcases le_or_gt z a with he|he
  · have h := mul_nonneg (mul_nonneg h1.le hp0)
      (show 0 ≤ 1-(1-z)/1000 by linarith)
    linarith only [h,pow_le_pow_left₀ hz he 4]
  rcases eq_or_lt_of_le hz' with h|h
  · subst z
    have h2 := D_mono h0 ha' (show m ∈ Set.Icc (0:ℝ) 1 from ⟨hm,hm'⟩)
      (show (1:ℝ) ∈ Set.Icc (0:ℝ) 1 from ⟨by norm_num,le_rfl⟩) hm'
    have h3 : D a 1 = 1-a := by unfold D U V; ring
    rw [h3] at h2
    have h4 : 1 ≤ p := by
      apply le_of_mul_le_mul_right _ (show 0 < 1-a by linarith)
      linarith only [stein,mul_le_mul_of_nonneg_left h2 hp0]
    linarith only [mul_nonneg h1.le (sub_nonneg.mpr h4)]
  by_contra! bad
  have hr : (1-a^4)*(1-(1-z)/1000)*p ≤ z^4-a^4 := by linarith only [bad]
  have mH := tangent ha ha' he hz' hm hp hp' hr
  have hH : H z ≤ 1 := by unfold H; linarith
  have hz0 : 0 < z := by linarith
  have hp1 : 0 < p := by
    by_contra! hp2
    have zp : 0 < z^2*(z-a) := mul_pos (by positivity) (by linarith)
    rw [le_antisymm hp2 hp0, zero_mul] at stein
    exact (not_le.mpr zp) stein
  have dh := D_mono h0 ha' (show m ∈ Set.Icc (0:ℝ) 1 from ⟨hm,hm'⟩)
    (show H z ∈ Set.Icc (0:ℝ) 1 from ⟨hm.trans mH,hH⟩) mH
  have e := mul_pos hp1 (G_pos h0 ha' (show 79/100 ≤ z by linarith) h)
  unfold G at e
  have hh := mul_le_mul_of_nonneg_right (stein.trans (mul_le_mul_of_nonneg_left dh hp0))
    (show 0 ≤ (z+a)*(z^2+a^2) by positivity)
  linarith only [e,hh,mul_le_mul_of_nonneg_left hr (sq_nonneg z)]

end Indicios.SharpRow
end
#print axioms Indicios.SharpRow.D_mono
#print axioms Indicios.SharpRow.row_bound
