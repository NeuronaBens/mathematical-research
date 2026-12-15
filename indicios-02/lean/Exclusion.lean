import SharpRow

/- The new scalar lemma feeds the aggregate obstruction.
   a = sqrt(2/pi), z = row norm, m = largest normalized coefficient.
   Stein and the sixth-moment consequence are the analytic inputs. -/
namespace IndiciosPrincipal
open Indicios.SharpRow

theorem outsideDiffuse {a z m p δ : ℝ}
    (ha : 7978/10000 ≤ a) (ha' : a ≤ 798/1000)
    (hz : 0 ≤ z) (hz' : z ≤ 1) (hm : 0 ≤ m) (hm' : m ≤ 1)
    (hp : z^3*m^3 ≤ p) (hp' : p ≤ z^3)
    (stein : z^2*(z-a) ≤ p*D a m)
    (moments : 1-p ≤ 11*(1-z))
    (hd : 0 < δ) (hd' : δ ≤ 1/1000)
    (hout : z ≤ a-δ ∨ a+δ ≤ z ∨ δ ≤ m) :
    (1/10^6)*δ^3*(1-p) ≤ 1-z^4-(1-a^4)*(1-p) := by
  have ha0 : 0 ≤ a := by linarith
  have h0 : 0 ≤ p := le_trans (by positivity) hp
  have h1 : p ≤ 1 := hp'.trans (pow_le_one₀ hz hz')
  have hd1 : δ^3 ≤ δ := by
    simpa using pow_le_pow_of_le_one hd.le (show δ ≤ 1 by linarith)
      (show 1 ≤ (3 : ℕ) by decide)
  have hca : (1:ℝ)/2 ≤ 1-a^4 := by linarith [pow_le_pow_left₀ ha0 ha' 4]
  have hca' : 1-a^4 ≤ 1 := by linarith [show 0 ≤ a^4 by positivity]
  have hc := row_bound ha ha' hz hz' hm hm' hp hp' stein
  have he : 2/5 ≤ a^3 := by
    linarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 7978/10000) ha 3]
  have lift : 2/5 ≤ a^3+a^2*z+a*z^2+z^3 := by
    linarith [show 0 ≤ a^2*z+a*z^2+z^3 by positivity]
  by_cases hlow : z ≤ a-δ
  · have hh := mul_le_mul (show δ ≤ a-z by linarith) lift
      (by norm_num : (0:ℝ) ≤ 2/5) (by linarith)
    linarith only [hh,hd1,hd,mul_nonneg (show 0 ≤ 1-a^4 by linarith) h0,
      mul_nonneg (show 0 ≤ δ^3 by positivity) h0]
  have hmass : (2/5)*δ^3 ≤ p := by
    rcases hout with h|h|h
    · contradiction
    · have hh := mul_le_mul (show δ ≤ z-a by linarith) lift
        (by norm_num : (0:ℝ) ≤ 2/5) (by linarith)
      have hnon := mul_nonneg (mul_nonneg (show 0 ≤ 1-a^4 by linarith) h0)
        (sub_nonneg.mpr hz')
      linarith only [hh,hd1,hc,hnon,mul_le_mul_of_nonneg_right hca' h0]
    · have h3 : 2/5 ≤ z^3 := by
        linarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 79/100)
          (show 79/100 ≤ z by linarith) 3]
      exact (mul_le_mul h3 (pow_le_pow_left₀ hd.le h 3)
        (by positivity) (by positivity)).trans hp
  have h2 := mul_le_mul hca hmass (by positivity) (by linarith)
  have h3 := mul_le_mul_of_nonneg_right h2 (sub_nonneg.mpr hz')
  have h4 := mul_le_mul_of_nonneg_left moments (show 0 ≤ δ^3 by positivity)
  linarith only [hc,h3,h4,mul_nonneg (show 0 ≤ δ^3 by positivity) (sub_nonneg.mpr h1)]

end IndiciosPrincipal
#print axioms IndiciosPrincipal.outsideDiffuse
