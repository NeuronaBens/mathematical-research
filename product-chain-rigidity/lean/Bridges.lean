import Bounds
import Exclusion

/- Connections between the real inequalities used in the papers.
All input bounds on moments, operators, matching and noise remain explicit. -/
namespace IndiciosPrincipal
open Finset Indicios.SharpRow

section Ternary

theorem oneContrast {a V m h e : ℝ}
    (ha : 124/125 < a) (ha' : a ≤ 1)
    (hV : a*(1-a) ≤ V) (hh : 73/100 ≤ h) (he : 0 ≤ e)
    (hmax : 1-m ≤ 50*(1-a)) (order : m*e*h ≤ 6*(1-a)) :
    e ≤ 14*V := by
  have hm : 3/5 ≤ m := by linarith
  have h1 := mul_le_mul_of_nonneg_right hm he
  have h2 := mul_le_mul h1 hh (by norm_num : (0:ℝ) ≤ 73/100)
    (mul_nonneg (by linarith) he)
  have h3 := mul_le_mul_of_nonneg_right ha.le (sub_nonneg.mpr ha')
  linarith only [hV,order,h2,h3,ha']

theorem remainingContrasts {a b r V g : ℝ}
    (hr : 0 ≤ r) (hr' : r ≤ 7/100)
    (ha : a ≤ 124/125) (hb : 0 ≤ b) (hab : b ≤ a)
    (hV : a*(1-a)+b*(1-b) ≤ V)
    (hgap : 1/(2*(1+2*r)) - (a+b+2*r^2) ≤ g) :
    21/50 - 125*V ≤ g := by
  have h1 := mul_le_mul_of_nonneg_left ha (hb.trans hab)
  have h2 := mul_le_mul_of_nonneg_left (hab.trans ha) hb
  have h3 := pow_le_pow_left₀ hr hr' 2
  have h4 : (25:ℝ)/57 ≤ 1/(2*(1+2*r)) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  linarith only [hV, hgap,h1,h2,h3,h4]

/-- Aggregate short proof. g is each five-step deficit divided by r squared.
The hypotheses charge distances after a single consistent site matching. -/
theorem ternaryShort {ι : Type*} [Fintype ι] (V g err : ι → ℝ)
    {B D : ℝ} (hB : 0 ≤ B) (hd : D ≤ ∑ i, err i)
    (hv : ∀ i, 0 ≤ V i) (hg : ∑ i, g i ≤ 1280*B)
    (hV : ∑ i, V i ≤ 52*B)
    (cases : ∀ i, (err i ≤ 2/3 ∧ 21/50 - 125*V i ≤ g i) ∨
      (err i ≤ 28*V i ∧ -140*V i ≤ g i)) :
    D ≤ (947728/63)*B ∧ D ≤ 16000*B := by
  have step (i : ι) :
      err i ≤ (100/63)*g i + (28+140*(100/63))*V i := by
    rcases cases i with h|h <;> linarith [h.1,h.2,hv i]
  have hs := sum_le_sum (s := univ) (fun i _ => step i)
  rw [sum_add_distrib, ← mul_sum, ← mul_sum] at hs
  constructor <;> linarith

end Ternary

section Diffuse

/-- The polynomial estimate in the Stein argument also
    controls proximity to a coordinate. No sixth moment is used. -/
theorem cubicSlack {a z m p : ℝ} (ha : 7978/10000 ≤ a) (ha' : a ≤ 798/1000)
    (hz : 0 ≤ z) (hz' : z ≤ 1) (hm : 0 ≤ m) (hm' : m ≤ 1)
    (hp : 0 ≤ p) (stein : z^2*(z-a) ≤ p*Indicios.SharpRow.D a m) :
    1-p ≤ 7*(1-z) := by
  have h0 : 0 ≤ a := by linarith
  have h1 := D_mono h0 ha' (show m ∈ Set.Icc (0:ℝ) 1 from ⟨hm,hm'⟩)
    (show (1:ℝ) ∈ Set.Icc (0:ℝ) 1 from ⟨by norm_num,le_rfl⟩) hm'
  have h2 : Indicios.SharpRow.D a 1 = 1-a := by unfold Indicios.SharpRow.D U V; ring
  rw [h2] at h1
  have h3 := mul_le_mul_of_nonneg_left h1 hp
  have h4 : 1-a+(1-a)*z+z^2 ≤ 7*(1-a) := by
    nlinarith [mul_nonneg (show 0 ≤ 1-a by linarith) (sub_nonneg.mpr hz')]
  have h5 := mul_le_mul_of_nonneg_right h4 (sub_nonneg.mpr hz')
  apply le_of_mul_le_mul_left _ (show 0 < 1-a by linarith)
  linarith only [stein,h3,h5]

theorem exclusionFromStein {a z m p δ : ℝ}
    (ha : 7978/10000 ≤ a) (ha' : a ≤ 798/1000)
    (hz : 0 ≤ z) (hz' : z ≤ 1) (hm : 0 ≤ m) (hm' : m ≤ 1)
    (hp : z^3*m^3 ≤ p) (hp' : p ≤ z^3)
    (stein : z^2*(z-a) ≤ p*Indicios.SharpRow.D a m)
    (hd : 0 < δ) (hd' : δ ≤ 1/1000)
    (hout : z ≤ a-δ ∨ a+δ ≤ z ∨ δ ≤ m) :
    (1/10^6)*δ^3*(1-p) ≤ 1-z^4-(1-a^4)*(1-p) := by
  have h := cubicSlack ha ha' hz hz' hm hm' (le_trans (by positivity) hp) stein
  exact outsideDiffuse ha ha' hz hz' hm hm' hp hp' stein (by linarith) hd hd' hout

end Diffuse
theorem outsideBand {a z m p δ : ℝ}
    (ha : 7978/10000 ≤ a) (ha' : a ≤ 798/1000)
    (hz : 0 ≤ z) (hz' : z ≤ 1) (hm : 0 ≤ m) (hm' : m ≤ 1)
    (hp : z^3*m^3 ≤ p) (hp' : p ≤ z^3)
    (stein : z^2*(z-a) ≤ p*D a m)
    (hd : 0 < δ)
    (hout : z ≤ a-δ ∨ a+δ ≤ z ∨ δ ≤ p) :
    (1/10^5)*δ*(1-p) ≤ 1-z^4-(1-a^4)*(1-p) := by
  have ha0 : 0 ≤ a := by linarith
  have h0 : 0 ≤ p := le_trans (by positivity) hp
  have h1 : p ≤ 1 := hp'.trans (pow_le_one₀ hz hz')
  have moments := cubicSlack ha ha' hz hz' hm hm' h0 stein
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
    linarith only [hh,hd,mul_nonneg (show 0 ≤ 1-a^4 by linarith) h0,
      mul_nonneg (show 0 ≤ δ by positivity) h0]
  have hmass : (2/5)*δ ≤ p := by
    rcases hout with h|h|h
    · contradiction
    · have hh := mul_le_mul (show δ ≤ z-a by linarith) lift
        (by norm_num : (0:ℝ) ≤ 2/5) (by linarith)
      have hnon := mul_nonneg (mul_nonneg (show 0 ≤ 1-a^4 by linarith) h0)
        (sub_nonneg.mpr hz')
      linarith only [hh,hc,hnon,mul_le_mul_of_nonneg_right hca' h0]
    · linarith
  have h2 := mul_le_mul hca hmass (by positivity) (by linarith)
  have h3 := mul_le_mul_of_nonneg_right h2 (sub_nonneg.mpr hz')
  have h4 := mul_le_mul_of_nonneg_left moments (show 0 ≤ δ by positivity)
  linarith only [hc,h3,h4,mul_nonneg (show 0 ≤ δ by positivity) (sub_nonneg.mpr h1)]


theorem varianceBandLower {v t : ℝ} (hv : 0 ≤ v) (ht : t ≤ 8/3)
    (hl : 1/20 ≤ t*v) : (1:ℝ)/3000 ≤ v^2 := by
  have h : 3/160 ≤ v := by nlinarith
  nlinarith

theorem varianceBandUpper (eta delta tau : ℝ)
    (h : eta = 1/10^6) (h' : delta = 1/10^34) (h'' : tau = 1/10^11) :
    3 * (2*(4*(eta+2*tau)+6*delta/eta)
         +(2*(8/eta^2)^2 + 4*((8/eta^2)^2+(15/eta^3)^2))
           * (tau*delta/(79/100)^3)) < 3/10^5 := by
  rw [h,h',h'']
  norm_num

theorem diffuseFourth {ι : Type*} [Fintype ι] (b : ι → ℝ)
    (z p : ℝ) (hz : 79/100 ≤ z) (hp : p ≤ 1/10^34)
    (hc : z^3*(∑ i, |b i|^3) = p) :
    (∀ i, |b i| ≤ 1/10^11) ∧
    ∑ i, (b i)^4 ≤ (1/10^11)*(1/10^34)/(79/100)^3 := by
  have h1 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 79/100) hz 3
  have h2 := mul_le_mul_of_nonneg_right h1
    (show 0 ≤ ∑ i, |b i|^3 by positivity)
  have h3 (i : ι) : |b i| ≤ 1/10^11 := by
    have h4 : |b i|^3 ≤ ∑ k, |b k|^3 :=
      single_le_sum (f := fun k => |b k|^3) (fun k _ => by positivity) (mem_univ i)
    by_contra! h5
    have h6 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/10^11) h5.le 3
    linarith only [h6,h4,h2,hc,hp]
  refine ⟨h3,?_⟩
  have h4 (i : ι) : (b i)^4 ≤ (1/10^11)*|b i|^3 := by
    have h := mul_le_mul_of_nonneg_right (h3 i) (show 0 ≤ |b i|^3 by positivity)
    rwa [← pow_succ',Even.pow_abs (by decide : Even 4)] at h
  have h5 := sum_le_sum (s := univ) fun i _ => h4 i
  rw [← mul_sum] at h5
  linarith only [h5,h2,hc,hp]

section Columns
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/- Charge low-mass columns to the cubic deficits of the excluded rows.
    The letter x here denotes the nonnegative magnitudes in one column. -/
omit [Fintype ι] [DecidableEq ι] in
theorem columnCharge (E : Finset ι) (x : ι → ℝ)
    {s v : ℝ} (hs : 0 ≤ s)
    (hcol : s/2 + ∑ i ∈ E, (x i)^2 ≤ 1)
    (hv : 0 ≤ v) (hv' : 3/4 ≤ s → 1/3000 ≤ v) :
    s ≤ 3/4 + 6000*v + ∑ i ∈ E, (4*(x i)^2 - 19/4*(x i)^3) := by
  have hbase : ∀ i ∈ E, (x i)^2 + s/2 ≤ 1 := by
    intro i hi
    have h : (x i)^2 ≤ ∑ k ∈ E, (x k)^2 :=
      single_le_sum (fun k _ => sq_nonneg (x k)) hi
    linarith
  have h1 (i : ι) (hi : i ∈ E) : x i ≤ 1 := by
    nlinarith [hbase i hi]
  have h2 (i : ι) (hi : i ∈ E) :
      s*(x i)^3 ≤ 4*((x i)^2-(x i)^3) := by
    have h : s ≤ 4*(1-x i) := by linarith [hbase i hi,sq_nonneg (x i - 1)]
    have h' : (x i)^3 ≤ (x i)^2 := by
      rw [pow_succ]; exact mul_le_of_le_one_right (sq_nonneg _) (h1 i hi)
    linarith only [mul_le_mul_of_nonneg_left h' hs,
      mul_le_mul_of_nonneg_right h (sq_nonneg (x i))]
  have h3 := sum_le_sum (s := E) h2
  rw [← mul_sum,← mul_sum,sum_sub_distrib] at h3
  have h4 : (∑ i ∈ E, (x i)^3) ≤ ∑ i ∈ E, (x i)^2 := by
    refine sum_le_sum (fun i hi => ?_)
    rw [pow_succ]
    exact mul_le_of_le_one_right (sq_nonneg _) (h1 i hi)
  have h5 : s ≤ 2 := by
    have : 0 ≤ ∑ i ∈ E, (x i)^2 := sum_nonneg fun i _ => sq_nonneg _
    linarith
  rw [sum_sub_distrib,← mul_sum,← mul_sum]
  rcases le_total s (3/4) with h|h
  · have h6 := mul_le_mul_of_nonneg_right h
      (show 0 ≤ 1-∑ i ∈ E, (x i)^3 by linarith)
    linarith only [h3,h6,hv]
  · linarith only [hv' h,h4,hcol,hs,h5]

theorem columnBudget (G : Finset ι) (x : ι → ι → ℝ) (s v p : ι → ℝ)
    (hs : ∀ j, 0 ≤ s j) (hs' : (∑ j, s j) = (G.card : ℝ))
    (hp : ∀ i, (∑ j, (x i j)^3) = p i)
    (hr : ∀ i, (∑ j, (x i j)^2) ≤ 1)
    (hc : ∀ j, s j/2 + ∑ i ∈ Gᶜ, (x i j)^2 ≤ 1)
    (hv : ∀ j, 0 ≤ v j)
    (hlo : ∀ j, 3/4 ≤ s j → 1/3000 ≤ v j)
    (hhi : (∑ j, v j) ≤ (G.card : ℝ)*(3/10^5)) :
    (G.card : ℝ) ≤ 68 * ∑ i ∈ Gᶜ, (1-p i) := by
  have h := sum_le_sum (s := univ) fun j _ =>
    columnCharge Gᶜ (fun i => x i j) (hs j) (hc j) (hv j) (hlo j)
  rw [hs', sum_add_distrib,sum_add_distrib,← mul_sum,sum_const,card_univ,
      nsmul_eq_mul, sum_comm (s := univ) (t := Gᶜ)] at h
  have h2 (i : ι) :
      (∑ j, (4*(x i j)^2 - 19/4*(x i j)^3)) ≤ 4-19/4*p i := by
    rw [sum_sub_distrib,← mul_sum,← mul_sum,hp]
    linarith [hr i]
  have h3 := sum_le_sum (s := Gᶜ) fun i _ => h2 i
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,← mul_sum] at h3
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul]
  have h4 : (G.card : ℝ) + (Gᶜ.card : ℝ) = (Fintype.card ι : ℝ) := by
    exact_mod_cast card_add_card_compl G
  have h5 : (0:ℝ) ≤ G.card := by positivity
  linarith only [h,h3,h4,h5,hhi]

end Columns
theorem bandFinal {m H W J U a : ℝ}
    (hW : W ≤ m+H) (hH : m ≤ 68*H) (h0 : 0 ≤ H)
    (hu : (1/10^5)*(1/10^34)*H ≤ U)
    (hJ : J ≤ W) (ha : 0 ≤ a) :
    (a+1/10^41)*J ≤ a*W + U := by
  have h := mul_le_mul_of_nonneg_left hJ ha
  linarith


/-- From explicit scalar Stein bounds and the two variance estimates to the
    ratio inequality. x denotes absolute correlations, p cubic row mass,
    z row norm, m largest normalized coefficient, L matching weight, G the
    diffuse rows, s their normalized column masses, v the column variances.
    The analytic hypotheses and the matching credit are proved on paper. -/
theorem jointBound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {a L : ℝ} (G : Finset ι) (x : ι → ι → ℝ) (z m p s v : ι → ℝ)
    (ha : 7978/10000 ≤ a) (ha' : a ≤ 798/1000)
    (hz : ∀ i, 0 ≤ z i) (hz' : ∀ i, z i ≤ 1)
    (hm : ∀ i, 0 ≤ m i) (hm' : ∀ i, m i ≤ 1)
    (hp : ∀ i, (z i)^3*(m i)^3 ≤ p i) (hp' : ∀ i, p i ≤ (z i)^3)
    (stein : ∀ i, (z i)^2*(z i-a) ≤ p i*Indicios.SharpRow.D a (m i))
    (outside : ∀ i ∈ Gᶜ, z i ≤ a-1/10^34 ∨ a+1/10^34 ≤ z i ∨ 1/10^34 ≤ p i)
    (hs : ∀ j, 0 ≤ s j) (hs' : (∑ j, s j) = (G.card : ℝ))
    (hcubic : ∀ i, (∑ j, (x i j)^3) = p i)
    (hr : ∀ i, (∑ j, (x i j)^2) ≤ 1)
    (hc : ∀ j, s j/2 + ∑ i ∈ Gᶜ, (x i j)^2 ≤ 1)
    (hv : ∀ j, 0 ≤ v j)
    (hlo : ∀ j, 3/4 ≤ s j → 1/3000 ≤ v j)
    (hhi : (∑ j, v j) ≤ (G.card : ℝ)*(3/10^5))
    (matching : (∑ i, p i) ≤ L) :
    (1-a^4+1/10^41)*((Fintype.card ι : ℝ)-L) ≤
      (Fintype.card ι : ℝ) - ∑ i, (z i)^4 := by
  have hvv := columnBudget G x s v p hs hs' hcubic hr hc hv hlo hhi
  have ha0 : 0 ≤ a := by linarith
  have hcoef : 0 ≤ 1-a^4 := by linarith [pow_le_pow_left₀ ha0 ha' 4]
  have hpos (i : ι) : 0 ≤ p i :=
    (mul_nonneg (pow_nonneg (hz i) 3) (pow_nonneg (hm i) 3)).trans (hp i)
  have hle (i : ι) : p i ≤ 1 := (hp' i).trans (pow_le_one₀ (hz i) (hz' i))
  have hh : 0 ≤ ∑ i ∈ Gᶜ, (1-p i) := sum_nonneg fun i _ => sub_nonneg.mpr (hle i)
  have count : (∑ i, (1-p i)) ≤ (G.card : ℝ) + ∑ i ∈ Gᶜ, (1-p i) := by
    rw [← sum_add_sum_compl G]
    refine add_le_add ?_ le_rfl
    have h := sum_le_card_nsmul G (fun i => 1-p i) 1
      (fun i _ => sub_le_self _ (hpos i))
    simpa using h
  have credit : (Fintype.card ι : ℝ)-L ≤ ∑ i, (1-p i) := by
    rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul]
    linarith
  have hu : (1/10^5)*(1/10^34) * (∑ i ∈ Gᶜ, (1-p i)) ≤
      ∑ i, (1-(z i)^4-(1-a^4)*(1-p i)) := by
    rw [mul_sum]
    refine le_trans (sum_le_sum (s := Gᶜ) fun i hi =>
      outsideBand ha ha' (hz i) (hz' i) (hm i) (hm' i) (hp i) (hp' i)
        (stein i) (by norm_num : (0:ℝ) < 1/10^34) (outside i hi)) ?_
    refine sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => ?_)
    have hl := row_bound ha ha' (hz i) (hz' i) (hm i) (hm' i) (hp i) (hp' i) (stein i)
    exact le_trans (div_nonneg (mul_nonneg (mul_nonneg hcoef (hpos i))
      (sub_nonneg.mpr (hz' i))) (by norm_num)) hl
  have h := bandFinal count (by linarith only [hh,hvv]) hh hu credit hcoef
  rw [sum_sub_distrib (f := fun i => 1-(z i)^4), ← mul_sum,
      sum_sub_distrib (f := fun _ => (1:ℝ)) (g := fun i => (z i)^4),
      sum_const,card_univ,nsmul_eq_mul] at h
  linarith only [h]


end IndiciosPrincipal
#print axioms IndiciosPrincipal.oneContrast
#print axioms IndiciosPrincipal.remainingContrasts
#print axioms IndiciosPrincipal.ternaryShort
#print axioms IndiciosPrincipal.cubicSlack
#print axioms IndiciosPrincipal.exclusionFromStein
#print axioms IndiciosPrincipal.outsideBand
#print axioms IndiciosPrincipal.varianceBandLower
#print axioms IndiciosPrincipal.varianceBandUpper
#print axioms IndiciosPrincipal.diffuseFourth
#print axioms IndiciosPrincipal.columnCharge
#print axioms IndiciosPrincipal.columnBudget
#print axioms IndiciosPrincipal.bandFinal
#print axioms IndiciosPrincipal.jointBound
