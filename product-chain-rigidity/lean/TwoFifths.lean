import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/- Independent arithmetic certificate for the proposed revision of Paper VI.
The probabilistic estimates and the matching step are proved in the audit text.
This file alone is not a formal proof of the universal bound. -/
namespace V6Audit

private theorem shifted {t : ℝ} (h : 81/100 ≤ t) (h' : t ≤ 1) :
    4*(5*t^2-3)^4 ≤ (19*t^2-15*t)^3 := by
  let u := t-81/100
  have hu : 0 ≤ u := sub_nonneg.mpr h
  have hpos : 0 ≤ (1-t)*(2500*u^7 + 16675*u^6 + (144945/4)*u^5 +
      (2802951/80)*u^4 + (883467/64)*u^3 + (2652891561/4000000)*u^2 +
      (3999020787/400000000)*u + 2277801/64000000) := by
    apply mul_nonneg (sub_nonneg.mpr h')
    positivity
  unfold u at hpos
  linarith only [hpos]

/-- z is the square root of the first mass. p and r are the absolute third
and fourth power sums of the actual (unnormalized) first coefficients. -/
theorem two_fifths {z p r : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1) (hp : 0 ≤ p)
    (hstein : 2*z^3*(z-4/5) ≤ p)
    (hmom : 19*(z^2)^2-15*z^2 ≤ 4*r)
    (hnorm : r^3 ≤ p^4) :
    (2/5:ℝ)*(1-p) ≤ 1-(z^2)^2 := by
  by_cases h : z ≤ 9/10
  · have h3 := pow_le_pow_left₀ hz h 3
    have h4 := pow_le_pow_left₀ hz h 4
    linarith only [h3,h4,hstein]
  · have ht : 81/100 ≤ z^2 := by nlinarith
    have hu : z^2 ≤ 1 := by nlinarith
    have ha : 0 ≤ 19*(z^2)^2 - 15*z^2 := by nlinarith [mul_nonneg (sq_nonneg z) (sub_nonneg.mpr ht)]
    have hb := pow_le_pow_left₀ ha hmom 3
    have hc : (5*(z^2)^2-3)^4 ≤ (2*p)^4 := by
      linarith only [shifted ht hu,hb,hnorm]
    by_contra hn
    have hd : 2*p < 5*(z^2)^2-3 := by linarith
    have he := pow_lt_pow_left₀ hd (by linarith : 0 ≤ 2*p) (by decide : (4:ℕ) ≠ 0)
    exact (not_lt.mpr hc) he

#print axioms two_fifths
end V6Audit
