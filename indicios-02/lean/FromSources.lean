import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

section















/-!
# Contraejemplo de control al perder un autovalor

La matriz K₀ tiene filas (5,5,2), (5,5,2), (2,2,8), divididas por 12.
Todos los cálculos se hacen con numeradores enteros. La biyección de dos
piezas conserva la matriz de transición completa y mezcla las coordenadas.
-/
namespace Indicios.Singular

abbrev A := Fin 3
abbrev Pair := A × A

def weight (i j : A) : Nat :=
  if i = 2 then (if j = 2 then 8 else 2) else (if j = 2 then 2 else 5)

def swap (a : A) : A := if a = 2 then 2 else if a = 0 then 1 else 0

def code (x : Pair) : Pair := (x.1, if x.1 = 2 then swap x.2 else x.2)

def two (x y : Pair) : Nat := weight x.1 y.1 * weight x.2 y.2

theorem rows : ∀ i : A, weight i 0 + weight i 1 + weight i 2 = 12 := by decide
theorem pos_symm : ∀ i j : A, 0 < weight i j ∧ weight i j = weight j i := by decide
theorem repeated : ∀ j : A, weight 0 j = weight 1 j := by decide
theorem involutive : ∀ x : Pair, code (code x) = x := by
  rintro ⟨a,b⟩
  exact (by decide : ∀ i j : A, code (code (i,j)) = (i,j)) a b
theorem injective (x y : Pair) (h : code x = code y) : x = y := by
  rw [← involutive x, ← involutive y, h]
theorem onto (y : Pair) : ∃ x, code x = y := ⟨code y, involutive y⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 400000 in
theorem preserves : ∀ x y : Pair, two (code x) (code y) = two x y := by
  rintro ⟨a,b⟩ ⟨c,d⟩
  exact (by decide : ∀ i j k l : A, two (code (i,j)) (code (k,l)) = two (i,j) (k,l)) a b c d

theorem genuine_mixture :
    (¬ ∃ h : A → A, ∀ x : Pair, (code x).2 = h x.1) ∧
    (¬ ∃ h : A → A, ∀ x : Pair, (code x).2 = h x.2) := by
  constructor
  · rintro ⟨h, hh⟩
    have h0 : (0:A) = h 0 := hh (0,0)
    have h1 : (1:A) = h 0 := hh (0,1)
    exact (by decide : (0:A) ≠ 1) (h0.trans h1.symm)
  · rintro ⟨h, hh⟩
    have h0 : (0:A) = h 0 := hh (0,0)
    have h1 : (1:A) = h 0 := hh (2,0)
    exact (by decide : (0:A) ≠ 1) (h0.trans h1.symm)

end Indicios.Singular

/-!
# Entropía en espacios finitos
Las funciones son masas, con logaritmos naturales. No se usa ninguna
convención sobre átomos de masa cero salvo en la primera definición.
-/
noncomputable section
namespace Indicios
open Finset
variable {Ω A I B : Type*} [Fintype Ω] [Fintype A] [Fintype I] [Fintype B]

def KL (p r : Ω → ℝ) := ∑ x, p x * Real.log (p x / r x)

def PosLaw (p : Ω → ℝ) : Prop := (∀ x, 0 < p x) ∧ (∑ x, p x) = 1

theorem log_mono_bound {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    a - b ≤ a * Real.log (a / b) := by
  have h := mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (div_pos hb ha)) ha.le
  rw [Real.log_div hb.ne' ha.ne', mul_sub, mul_sub, mul_div_cancel₀ _ ha.ne', mul_one] at h
  rw [Real.log_div ha.ne' hb.ne']
  linarith

theorem KL_nonneg {p r : Ω → ℝ} (hp : PosLaw p) (hr : PosLaw r) : 0 ≤ KL p r := by
  have h := sum_le_sum (s := univ) (fun x _ => log_mono_bound (hp.1 x) (hr.1 x))
  rw [sum_sub_distrib, hp.2, hr.2, sub_self] at h
  exact h

open scoped Classical in
def push (p : Ω → ℝ) (f : Ω → A) (a : A) : ℝ :=
  ∑ x, if f x = a then p x else 0

theorem push_expect (p : Ω → ℝ) (f : Ω → A) (g : A → ℝ) :
    (∑ a, push p f a * g a) = ∑ x, p x * g (f x) := by
  classical
  simp only [push, sum_mul]
  rw [sum_comm]
  simp [ite_mul]

theorem PosLaw.push {p : Ω → ℝ} (hp : PosLaw p) {f : Ω → A} (hf : Function.Surjective f) :
    PosLaw (Indicios.push p f) := by
  classical
  constructor
  · intro a
    obtain ⟨x,hx⟩ := hf a
    apply sum_pos'
    · intro y _
      split
      · exact (hp.1 y).le
      · exact le_rfl
    · exact ⟨x, mem_univ _, by simp [hx, hp.1]⟩
  · simpa [hp.2] using push_expect p f (fun _ => 1)

/-- Descomposición exacta al agrupar por una observación. -/
theorem data_processing {p r : Ω → ℝ} (hp : PosLaw p) (hr : PosLaw r)
    {f : Ω → A} (hf : Function.Surjective f) :
    KL (push p f) (push r f) ≤ KL p r := by
  let s x := push p f (f x) / push r f (f x)
  have hsp (x : Ω) : 0 < s x := div_pos ((hp.push hf).1 _) ((hr.push hf).1 _)
  have hr' : PosLaw (fun x => r x * s x) := by
    refine ⟨fun x => mul_pos (hr.1 x) (hsp x), ?_⟩
    unfold s
    rw [← push_expect r f (fun a => push p f a / push r f a)]
    simpa only [mul_div_cancel₀ _ ((hr.push hf).1 _).ne'] using (hp.push hf).2
  have h := KL_nonneg hp hr'
  have eq : KL p (fun x => r x * s x) = KL p r - KL (push p f) (push r f) := by
    unfold KL
    rw [push_expect p f (fun a => Real.log (push p f a / push r f a)), ← sum_sub_distrib]
    refine sum_congr rfl ?_
    intro x _
    change p x * Real.log (p x / (r x * s x)) =
      p x * Real.log (p x / r x) - p x * Real.log (s x)
    rw [← div_div, Real.log_div (div_pos (hp.1 x) (hr.1 x)).ne' (hsp x).ne', mul_sub]
  exact sub_nonneg.mp (eq ▸ h)

/-- Producto de leyes de probabilidad positivas. -/
def tensor (p : I → A → ℝ) (x : I → A) : ℝ := ∏ i, p i (x i)

variable [DecidableEq I]

theorem posTensor {p : I → A → ℝ} (hp : ∀ i, PosLaw (p i)) : PosLaw (tensor p) := by
  constructor
  · exact fun x => prod_pos fun i _ => (hp i).1 (x i)
  · unfold tensor
    rw [← Fintype.prod_sum]
    simp [fun i => (hp i).2]

def marg (p : (I → A) → ℝ) (i : I) := push p (fun x => x i)
def loss (p : (I → A) → ℝ) := KL p (tensor (marg p))

theorem posMarg {p : (I → A) → ℝ} (hp : PosLaw p) (i : I) : PosLaw (marg p i) :=
  hp.push (fun a => ⟨fun _ => a, rfl⟩)

theorem loss_nonneg {p : (I → A) → ℝ} (hp : PosLaw p) : 0 ≤ loss p :=
  KL_nonneg hp (posTensor (posMarg hp))

omit [DecidableEq I] in
theorem log_tensor {r : I → A → ℝ} (hr : ∀ i, PosLaw (r i)) (x : I → A) :
    Real.log (tensor r x) = ∑ i, Real.log (r i (x i)) := by
  exact Real.log_prod univ (fun i => r i (x i)) fun i _ => ((hr i).1 (x i)).ne'

theorem KL_tensor {p : (I → A) → ℝ} (hp : PosLaw p) {r : I → A → ℝ}
    (hr : ∀ i, PosLaw (r i)) :
    KL p (tensor r) = loss p + ∑ i, KL (marg p i) (r i) := by
  have h (i : I) : KL (marg p i) (r i) =
      ∑ x, p x * Real.log (marg p i (x i) / r i (x i)) :=
    push_expect p (fun x => x i) (fun a => Real.log (marg p i a / r i a))
  simp_rw [h]
  unfold loss KL
  rw [sum_comm (s := (univ : Finset I)), ← sum_add_distrib]
  refine sum_congr rfl ?_
  intro x _
  rw [Real.log_div (hp.1 x).ne' ((posTensor hr).1 x).ne',
      Real.log_div (hp.1 x).ne' ((posTensor (posMarg hp)).1 x).ne',
      log_tensor hr, log_tensor (posMarg hp), ← mul_sum]
  have hv (i : I) := Real.log_div ((posMarg hp i).1 (x i)).ne' ((hr i).1 (x i)).ne'
  simp_rw [hv]
  rw [sum_sub_distrib]
  ring

/-- Versión por fibra de la desigualdad condicional del artículo.
Si la ley de referencia es producto, el coste total supera la suma marginal. -/
theorem sum_marginal_le {p : (I → A) → ℝ} (hp : PosLaw p) {r : I → A → ℝ}
    (hr : ∀ i, PosLaw (r i)) :
    (∑ i, KL (marg p i) (r i)) ≤ KL p (tensor r) := by
  rw [KL_tensor hp hr]
  exact le_add_of_nonneg_left (loss_nonneg hp)

end Indicios
end

/-! # Subaditividad, incluso con ceros en los eventos condicionados. -/
noncomputable section
open Finset
namespace Indicios
variable {Ω A I J : Type*} [Fintype Ω] [Fintype A] [Fintype I] [Fintype J] [DecidableEq I]

def Law (p : Ω → ℝ) : Prop := (∀ x, 0 ≤ p x) ∧ (∑ x, p x) = 1
def H (p : Ω → ℝ) : ℝ := -(∑ x, p x * Real.log (p x))

theorem law_marg {p : (I → A) → ℝ} (hp : Law p) (i : I) : Law (marg p i) := by
  classical
  constructor
  · intro a
    exact sum_nonneg fun x _ => by split <;> simp [hp.1]
  · simpa [marg,hp.2] using push_expect p (fun x => x i) (fun _ => 1)

theorem mass_marg {p : (I → A) → ℝ} (hp : Law p) (i : I) (x : I → A) :
    p x ≤ marg p i (x i) := by
  classical
  unfold marg push
  let g := fun y : I → A => if y i = x i then p y else 0
  have h : ∀ y ∈ univ, 0 ≤ g y := by
    intro y _
    unfold g
    split <;> simp [hp.1]
  have hh := single_le_sum h (mem_univ x)
  simpa [g] using hh

theorem tensor_mass {r : I → A → ℝ} (hr : ∀ i, Law (r i)) :
    (∑ x, tensor r x) = 1 := by
  unfold tensor
  rw [← Fintype.prod_sum]
  simp [fun i => (hr i).2]

/-- Sin dividir por cero. -/
theorem subadditive_entropy {p : (I → A) → ℝ} (hp : Law p) :
    H p ≤ ∑ i, H (marg p i) := by
  let r := tensor (marg p)
  have bnd (x : I → A) :
      p x - r x ≤ p x * Real.log (p x) - ∑ i, p x * Real.log (marg p i (x i)) := by
    rcases (hp.1 x).eq_or_lt with hz|hx
    · have hr : 0 ≤ r x := prod_nonneg fun i _ => (law_marg hp i).1 _
      simp [← hz, hr]
    · have hm (i) : 0 < marg p i (x i) := hx.trans_le (mass_marg hp i x)
      have hr : 0 < r x := prod_pos fun i _ => hm i
      have h := log_mono_bound hx hr
      rw [Real.log_div hx.ne' hr.ne', mul_sub] at h
      have he : Real.log (r x) = ∑ i, Real.log (marg p i (x i)) :=
        Real.log_prod univ (fun i => marg p i (x i)) fun i _ => (hm i).ne'
      rw [he,mul_sum] at h
      exact h
  have h := sum_le_sum (s := univ) (fun x _ => bnd x)
  have ht : ∑ x, r x = 1 := tensor_mass (law_marg hp)
  rw [sum_sub_distrib, hp.2, ht, sum_sub_distrib, sum_comm (t := (univ : Finset I))] at h
  have hpush (i : I) : ∑ x, p x * Real.log (marg p i (x i)) =
      ∑ a, marg p i a * Real.log (marg p i a) :=
    (push_expect p (fun x => x i) (fun a => Real.log (marg p i a))).symm
  simp_rw [hpush] at h
  unfold H
  rw [sum_neg_distrib]
  linarith

/-- Si la ley previa es producto, su entropía es aditiva, incluso en una fibra. -/
theorem product_entropy {p : (I → A) → ℝ} (hp : Law p)
    (hind : ∀ x, p x = tensor (marg p) x) :
    H p = ∑ i, H (marg p i) := by
  have hpt (x : I → A) : p x * Real.log (p x) =
      ∑ i, p x * Real.log (marg p i (x i)) := by
    rcases (hp.1 x).eq_or_lt with hz|hx
    · simp [← hz]
    · have he : Real.log (p x) = ∑ i, Real.log (marg p i (x i)) := by
        calc
          _ = Real.log (tensor (marg p) x) := congrArg _ (hind x)
          _ = _ := Real.log_prod univ (fun i => marg p i (x i)) fun i _ => (hx.trans_le (mass_marg hp i x)).ne'
      rw [he, mul_sum]
  unfold H
  simp_rw [hpt]
  rw [sum_comm, sum_neg_distrib]
  congr 1
  exact sum_congr rfl fun i _ =>
    (push_expect p (fun x => x i) (fun a => Real.log (marg p i a))).symm

/-- Dentro de una clase C fija, p es la ley de las salidas conservadas.
Las r j son las leyes tras conocer los valores adicionales y w son sus pesos.
No hace falta exigir positividad estricta a ninguna fibra. -/
theorem gains_in_fiber {p : (I → A) → ℝ} (hp : Law p)
    (hind : ∀ x, p x = tensor (marg p) x)
    (r : J → (I → A) → ℝ) (hr : ∀ j, Law (r j)) (w : J → ℝ) (hw : ∀ j, 0 ≤ w j) :
    (∑ i, (H (marg p i) - ∑ j, w j * H (marg (r j) i))) ≤
      H p - ∑ j, w j * H (r j) := by
  rw [sum_sub_distrib, product_entropy hp hind, sum_comm (s := (univ : Finset I))]
  apply sub_le_sub_left
  refine sum_le_sum fun j _ => ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (subadditive_entropy (hr j)) (hw j)

end Indicios
end

/-!
# Retardos. El paso t → t+1 se obtiene marginalizando la coordenada central.
No se requiere que ninguna salida individual sea markoviana.
-/
noncomputable section
namespace Indicios
open Finset

variable {A B : Type*} [Fintype A] [Fintype B]

def joinLaw (p : A → ℝ) (L : A → B → ℝ) (xy : A × B) :=
  p xy.1 * L xy.1 xy.2

theorem joinPos {p : A → ℝ} (hp : PosLaw p) {L : A → B → ℝ}
    (hL : ∀ x, PosLaw (L x)) : PosLaw (joinLaw p L) := by
  refine ⟨fun x => mul_pos (hp.1 _) ((hL _).1 _), ?_⟩
  rw [Fintype.sum_prod_type]
  simp only [joinLaw, ← mul_sum, fun x => (hL x).2, mul_one, hp.2]

theorem KL_chain {p r : A → ℝ} {L M : A → B → ℝ}
    (hp : PosLaw p) (hr : PosLaw r)
    (hL : ∀ x, PosLaw (L x)) (hM : ∀ x, PosLaw (M x)) :
    KL (joinLaw p L) (joinLaw r M) =
     KL p r + ∑ a, p a * KL (L a) (M a) := by
  unfold KL
  rw [Fintype.sum_prod_type, ← sum_add_distrib]
  refine sum_congr rfl ?_
  intro a _
  have h (b : B) : joinLaw p L (a,b) * Real.log (joinLaw p L (a,b) / joinLaw r M (a,b)) =
      (p a * Real.log (p a / r a)) * L a b +
        p a * (L a b * Real.log (L a b / M a b)) := by
    have x := hp.1 a
    have y := hr.1 a
    have u := (hL a).1 b
    have v := (hM a).1 b
    simp only [joinLaw, Real.log_div (mul_pos x u).ne' (mul_pos y v).ne',
      Real.log_div x.ne' y.ne', Real.log_div u.ne' v.ne',
      Real.log_mul x.ne' u.ne', Real.log_mul y.ne' v.ne']
    ring
  simp_rw [h]
  rw [sum_add_distrib, ← mul_sum, (hL a).2, mul_one, ← mul_sum]

/-- Invariancia del primer instante al avanzar la cadena estacionaria. -/
def invariant (μ : A → ℝ) (L : A → A → ℝ) :=
  ∀ b, ∑ a, μ a * L a b = μ b

def advance (p : A × A → ℝ) (L : A → A → ℝ) : A × A → ℝ :=
  push (joinLaw p (fun x => L x.2)) (fun v => (v.1.1, v.2))

omit [Fintype A] in
theorem dropSurj (hA : Nonempty A) :
    Function.Surjective (fun v : (A × A) × A => (v.1.1,v.2)) :=
  fun x => ⟨((x.1, hA.some),x.2), rfl⟩

theorem last_marginal (p : A × A → ℝ) (L : A → A → ℝ) (y : A) :
    push (advance p L) Prod.snd y = ∑ b, push p Prod.snd b * L b y := by
  classical
  have point (q : A × A → ℝ) (f : A × A → A) :
      push q f y = ∑ z, q z * (if f z = y then 1 else 0) := by
    simp [push, mul_ite]
  rw [point, advance, push_expect _ _ (fun a : A × A => if a.2 = y then 1 else 0),
    push_expect p Prod.snd (fun a => L a y), Fintype.sum_prod_type]
  simp [joinLaw, mul_ite]

def endpoints (μ : A → ℝ) (L : A → A → ℝ) : ℕ → A × A → ℝ
  | 0 => joinLaw μ L
  | t+1 => advance (endpoints μ L t) L

theorem endpointLaw [Nonempty A] {μ : A → ℝ} {L : A → A → ℝ}
    (hp : PosLaw μ) (hL : ∀ a, PosLaw (L a)) (t : ℕ) :
    PosLaw (endpoints μ L t) := by
  induction t with
  | zero => exact joinPos hp hL
  | succ t ih => exact (joinPos ih (fun x => hL x.2)).push (dropSurj inferInstance)

theorem stationary_endpoints {μ : A → ℝ} {L : A → A → ℝ}
    (hi : invariant μ L) (t : ℕ) : push (endpoints μ L t) Prod.snd = μ := by
  classical
  induction t with
  | zero =>
    funext y
    rw [endpoints, push, Fintype.sum_prod_type]
    simpa [joinLaw] using hi y
  | succ t ih =>
    funext y
    rw [endpoints, last_marginal, ih]
    exact hi y

/-- La primera pareja se numera 0. Hay t+1 transiciones. -/
theorem lag_KL [Nonempty A] {μ : A → ℝ} {L M : A → A → ℝ}
    (hp : PosLaw μ) (hL : ∀ a, PosLaw (L a)) (hM : ∀ a, PosLaw (M a))
    (hi : invariant μ L) (t : ℕ) :
    KL (endpoints μ L t) (endpoints μ M t) ≤
    ((t:ℝ) + 1) * KL (joinLaw μ L) (joinLaw μ M) := by
  have hz : KL μ μ = 0 := by
    unfold KL
    exact sum_eq_zero fun i _ => by rw [div_self (hp.1 i).ne', Real.log_one, mul_zero]
  induction t with
  | zero => simp [endpoints]
  | succ t ih =>
    have hpL := endpointLaw hp hL t
    have hpM := endpointLaw hp hM t
    have h := data_processing (joinPos hpL (fun x => hL x.2))
      (joinPos hpM (fun x => hM x.2)) (dropSurj inferInstance)
    rw [KL_chain hpL hpM (fun x => hL x.2) (fun x => hM x.2)] at h
    have he := push_expect (endpoints μ L t) Prod.snd (fun a => KL (L a) (M a))
    rw [stationary_endpoints hi] at he
    have heq := KL_chain hp hp hL hM
    rw [hz,zero_add] at heq
    rw [← he, ← heq] at h
    refine h.trans ?_
    push_cast
    linarith

end Indicios
end

/-!
# El paso aritmético para alfabetos primos

Los recuentos usan solo naturales. El espacio de valores puede tener cualquier
orden total compatible con la suma, incluido un orden lexicográfico.
-/
open Finset
namespace Indicios

theorem primeMultiplicity {ι : Type*} [Fintype ι] {q : ℕ} (hq : q.Prime)
    (c : ι → ℕ) (hc : ∀ i, 0 < c i ∧ c i ≤ q) (k : ℕ)
    (mass : q * (∏ i, c i) = q ^ Fintype.card ι * k) :
    (univ.filter (fun i => c i < q)).card ≤ 1 := by
  classical
  let s := univ.filter fun i => c i < q
  let t := univ.filter fun i => ¬ c i < q
  have ht : ∏ i ∈ t, c i = q ^ t.card := by
    calc
      _ = ∏ _i ∈ t, q := prod_congr rfl fun i hi =>
        le_antisymm (hc i).2 (le_of_not_gt (mem_filter.mp hi).2)
      _ = _ := prod_const _
  have hall : (∏ i, c i) = (∏ i ∈ s, c i) * q ^ t.card := by
    rw [← ht]
    exact (prod_filter_mul_prod_filter_not univ (fun i => c i < q) c).symm
  have hcard : Fintype.card ι = s.card + t.card := by
    have h := sum_filter_add_sum_filter_not univ (fun i => c i < q) (fun _ => (1 : ℕ))
    simpa [s,t] using h.symm
  change s.card ≤ 1
  apply le_of_not_gt
  intro h
  obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le (show 2 ≤ s.card by omega)
  have hp : 0 < q ^ t.card := pow_pos hq.pos _
  have he : (∏ i ∈ s, c i) = q * (q ^ u * k) := by
    apply Nat.eq_of_mul_eq_mul_left hq.pos
    apply Nat.eq_of_mul_eq_mul_right hp
    rw [mul_assoc q, ← hall, mass, hcard, hu, pow_add, pow_add]
    ring
  have hd : q ∣ ∏ i ∈ s, c i := ⟨_, he⟩
  obtain ⟨i, hi, hiq⟩ := (hq.prime.dvd_finset_prod_iff c).mp hd
  exact (not_le_of_gt (mem_filter.mp hi).2) (Nat.le_of_dvd (hc i).1 hiq)

section
variable {ι G : Type*} [Fintype ι] [DecidableEq ι] [AddCommMonoid G] [LinearOrder G]
  [IsOrderedCancelAddMonoid G] {q : ℕ}

/-- Misma ley que un símbolo uniforme, escrita por multiplicidades. -/
def SingleLaw (f : (ι → Fin q) → G) : Prop :=
  ∃ g : Fin q → G, ∀ b : G,
    q * (∑ z : ι → Fin q, if f z = b then 1 else 0) =
      q ^ Fintype.card ι * ∑ a : Fin q, if g a = b then 1 else 0

/-- Una suma con esa ley tiene a lo sumo un sumando no constante. -/
theorem oneInput (hq : q.Prime) (h : ι → Fin q → G)
    (law : SingleLaw (fun z => ∑ i, h i (z i))) :
    ∀ i j, (∃ a b, h i a ≠ h i b) → (∃ a b, h j a ≠ h j b) → i = j := by
  classical
  haveI : NeZero q := ⟨hq.ne_zero⟩
  have hx : ∀ i, ∃ a : Fin q, ∀ b, h i a ≤ h i b := by
    intro i
    obtain ⟨a, _, ha⟩ := exists_min_image univ (h i) univ_nonempty
    exact ⟨a, fun b => ha b (mem_univ _)⟩
  choose x hx using hx
  let c (i : ι) := ∑ a : Fin q, if h i a = h i (x i) then 1 else (0:ℕ)
  have cc (i) : c i = (univ.filter (fun a => h i a = h i (x i))).card := by
    simp only [c, ← sum_filter, sum_const, smul_eq_mul, mul_one]
  have hc (i) : 0 < c i ∧ c i ≤ q := by
    rw [cc]
    exact ⟨card_pos.mpr ⟨x i, by simp⟩, by simpa using
      (card_filter_le (s := (univ : Finset (Fin q))) (fun a => h i a = h i (x i)))⟩
  have hh (z : ι → Fin q) :
      (∑ i, h i (z i)) = ∑ i, h i (x i) ↔ ∀ i, h i (z i) = h i (x i) := by
    constructor
    · intro he i
      by_contra ne
      have hlt := sum_lt_sum (s := univ) (f := fun k => h k (x k))
        (g := fun k => h k (z k)) (fun k _ => hx k _) ⟨i, mem_univ _, lt_of_le_of_ne (hx i _) (Ne.symm ne)⟩
      exact hlt.ne he.symm
    · intro he
      exact sum_congr rfl fun i _ => he i
  have fiber : (∏ i, c i) =
      ∑ z : ι → Fin q, if (∑ i, h i (z i)) = ∑ i, h i (x i) then 1 else 0 := by
    unfold c
    rw [Fintype.prod_sum]
    refine sum_congr rfl ?_
    intro z _
    simp only [hh]
    split
    · rename_i he
      simp [he]
    · rename_i hn
      push_neg at hn
      obtain ⟨i, hi⟩ := hn
      exact prod_eq_zero (mem_univ i) (if_neg hi)
  obtain ⟨g, hg⟩ := law
  have bound := primeMultiplicity hq c hc
    (∑ a, if g a = ∑ i, h i (x i) then 1 else 0) (by rw [fiber]; exact hg _)
  have active (i) (hi : ∃ a b, h i a ≠ h i b) : i ∈ univ.filter fun l => c l < q := by
    obtain ⟨a,b,hab⟩ := hi
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rw [cc]
    have hlt : (univ.filter fun y => h i y = h i (x i)).card <
        (univ : Finset (Fin q)).card := by
      apply card_lt_card
      refine ⟨filter_subset _ _, fun hsub => hab ?_⟩
      exact ((mem_filter.mp (hsub (mem_univ a))).2).trans
        ((mem_filter.mp (hsub (mem_univ b))).2).symm
    simpa using hlt
  intro i j hi hj
  exact card_le_one.mp bound i (active i hi) j (active j hj)

end
end Indicios

/-!
# Cancelación en bloques. No se asume que el núcleo truncado sea
una matriz de transición para retardos pequeños.
-/
namespace Indicios
open Finset
variable {Ω Z I : Type*} [Fintype Ω] [Fintype Z] [Fintype I] [DecidableEq Z]

/-- Las masas agrupadas anulan cualquier contraste constante en cada bloque. -/
theorem blocks (b : Ω → Z) (P Q : Ω → ℝ) (w : Z → ℝ)
    (h : ∀ z, (∑ x, if b x = z then P x else 0) =
              ∑ x, if b x = z then Q x else 0) :
    ∑ x, w (b x) * (P x - Q x) = 0 := by
  have key (p : Ω → ℝ) : (∑ z, w z * ∑ x, if b x = z then p x else 0) =
      ∑ x, w (b x) * p x := by
    simp only [mul_sum]
    rw [sum_comm]
    simp [mul_ite]
  simp only [mul_sub, sum_sub_distrib]
  rw [← key P, ← key Q]
  simp_rw [h,sub_self]

/-- Toda la diferencia viene de los restos de Taylor. -/
theorem cancelLinear (b : Ω → Z) (P Q : Ω → ℝ) (base : Z → ℝ)
    (f df : ℝ → ℝ) (c : ℝ)
    (h : ∀ z, (∑ x, if b x = z then P x else 0) =
              ∑ x, if b x = z then Q x else 0) :
    let r := fun (y a : ℝ) => f y - f a - df a * (y-a) - c * (y-a)^2
    (∑ x, f (P x)) - (∑ x, f (Q x)) =
      c * ((∑ x, (P x - base (b x))^2) - ∑ x, (Q x - base (b x))^2) +
      ∑ x, (r (P x) (base (b x)) - r (Q x) (base (b x))) := by
  dsimp only
  have he := blocks b P Q (fun z => df (base z)) h
  conv_lhs => rw [← sub_zero ((∑ x, f (P x)) - (∑ x, f (Q x))), ← he]
  rw [← sum_sub_distrib, ← sum_sub_distrib, ← sum_sub_distrib, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => by ring

/-- Norma de Frobenius de una suma de proyectores ortogonales
aplanados como funciones en Ω. -/
theorem frobenius (P : I → Ω → ℝ) (a : I → ℝ) [DecidableEq I]
    (orth : ∀ i j, ∑ x, P i x * P j x = if i = j then 1 else 0) :
    (∑ x, (∑ i, a i * P i x)^2) = ∑ i, (a i)^2 := by
  have swap (x : Ω) :
      (∑ i, a i * P i x)^2 = ∑ i, ∑ j, a i * a j * (P i x * P j x) := by
    rw [sq, sum_mul]
    apply sum_congr rfl
    intro i _
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  simp_rw [swap]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro i _
  rw [sum_comm]
  simp_rw [← mul_sum, orth]
  simp [mul_ite, sq]

/-- En un producto de dos o más autovalores estrictamente contractivos,
cada factor ha de ser de un nivel anterior. -/
theorem earlier {ι : Type*} [DecidableEq ι] (s : Finset ι) (u : ι → ℝ)
    (hs : 2 ≤ s.card) (hu : ∀ i ∈ s, 0 < u i ∧ u i < 1)
    (i : ι) (hi : i ∈ s) : ∏ j ∈ s, u j < u i := by
  rw [← mul_prod_erase s u hi]
  have hn : (s.erase i).Nonempty := card_pos.mp (by rw [card_erase_of_mem hi]; omega)
  have he : (∏ j ∈ s.erase i, u j) < ∏ _j ∈ s.erase i, (1:ℝ) := by
    exact prod_lt_prod_of_nonempty (fun j hj => (hu j (mem_of_mem_erase hj)).1)
      (fun j hj => (hu j (mem_of_mem_erase hj)).2) hn
  simp only [prod_const_one] at he
  exact mul_lt_of_lt_one_right (hu i hi).1 he

omit [Fintype Ω] in
/-- Si conocemos B(H) y B respeta los sumandos simples y fija el término
de interacción, la descomposición es aditiva. -/
theorem removeInteractions {ι : Type*} [Fintype ι] (x : ι → Ω → ℝ)
    (h e : ι → ℝ → ℝ) (H p : Ω → ℝ) (B : (Ω → ℝ) → Ω → ℝ)
    (i : ι) (a : ℝ → ℝ)
    (hexp : ∀ z, H z = (∑ j, h j (x j z)) + p z)
    (hproj : ∀ z, B H z = (∑ j, e j (x j z)) + p z)
    (hinfo : ∀ z, B H z = a (x i z)) :
    ∃ g : ι → ℝ → ℝ, ∀ z, H z = ∑ j, g j (x j z) := by
  classical
  refine ⟨fun j u => (h j u - e j u) + if j = i then a u else 0, ?_⟩
  intro z
  rw [sum_add_distrib, sum_sub_distrib]
  simp only [sum_ite_eq', mem_univ, if_true]
  linarith [hexp z, hproj z, hinfo z]

end Indicios

/-!
# Dos pasos de uniformidad que podrían confundirse con argumentos puntuales.
Las variables de error de esta sección son números reales.
-/
namespace Indicios
open Finset Filter Topology

/-- De la cota de cuarto momento a la dicotomía de reemplazos. -/
theorem small_change {u v eps k : ℝ} (_he : 0 ≤ eps) (hv : 0 ≤ v)
    (hd : u ≤ 2 * eps + k * v) (hclose : v ≤ u + 2 * eps)
    (hk : k ≤ 1/2) : u ≤ 6 * eps := by
  nlinarith [mul_le_mul_of_nonneg_right hk hv]

/-- Las influencias minúsculas no pueden acumularse hasta cruzar la brecha. -/
theorem small_union {ι : Type*} [DecidableEq ι]
    (u : Finset ι → ℝ) {eps tau : ℝ} (he : 0 ≤ eps) (ht : 12 * eps < tau)
    (start : u ∅ = 0)
    (step : ∀ (s : Finset ι) i, i ∉ s → u (insert i s) ≤ u s + u {i})
    (gap : ∀ s, u s ≤ tau → u s ≤ 6 * eps)
    (a : Finset ι) (ha : ∀ i ∈ a, u {i} ≤ tau) : u a ≤ 6 * eps := by
  induction a using Finset.induction_on with
  | empty => rw [start]; positivity
  | @insert i s hi ih =>
    have h1 := gap _ (ha i (mem_insert_self _ _))
    have h2 := ih (fun j hj => ha j (mem_insert_of_mem hj))
    apply gap
    linarith [step s i hi]

/-- Un error raro cuesta linealmente si la parte suavizada es pequeña. -/
theorem rare_cost {e D κ a b : ℝ} (he : 0 ≤ e) (hD : 0 ≤ D) (hk : 0 < κ)
    (h : κ * Real.sqrt (2*e) - a - b ≤ Real.sqrt (2*D))
    (hsmall : a + b ≤ κ * Real.sqrt (2*e) / 2) :
    (κ^2/4) * e ≤ D := by
  have hl : κ * Real.sqrt (2*e) / 2 ≤ Real.sqrt (2*D) := by linarith
  have hs := pow_le_pow_left₀ (by positivity) hl 2
  rw [div_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at hs
  linarith

/-- Una versión cuantitativa de la reducción de escala. El parámetro d
es la distancia total (no dividida por el número de coordenadas). -/
theorem reduce_scale {d B good m b c : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hgood : b * good ≤ B) (hbad : c * m ≤ B) (hfill : d ≤ m + good) :
    (b*c/(b+c)) * d ≤ B := by
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < b+c)]
  nlinarith [mul_le_mul_of_nonneg_left hfill (show 0 ≤ b*c by positivity),
    mul_le_mul_of_nonneg_left hgood hc.le, mul_le_mul_of_nonneg_left hbad hb.le]

/-- De dos límites sucesivos al límite del déficit medio.
No se presupone convergencia uniforme en t. -/
theorem successive_limits (a : ℕ → ℝ) (z : ℕ → ℕ → ℝ) (err : ℕ → ℝ)
    (hn : ∀ n, 0 ≤ a n) (he : Tendsto err atTop (𝓝 0))
    (hz : ∀ t, Tendsto (z t) atTop (𝓝 0))
    (hub : ∀ᶠ t in atTop, ∀ᶠ n in atTop, a n ≤ z t n + err t) :
    Tendsto a atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hε2 : 0 < ε/2 := half_pos hε
  obtain ⟨t, ht, ht'⟩ := (hub.and (he.eventually (gt_mem_nhds hε2))).exists
  filter_upwards [ht, (hz t).eventually (gt_mem_nhds hε2)] with n h1 h2
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hn n)]
  change err t < ε/2 at ht'
  change z t n < ε/2 at h2
  linarith

theorem missing_count {ι : Type*} (s : Finset ι) (r : ι → ℕ) (k : ℕ)
    (hr : ∀ i ∈ s, r i ≤ k) :
    ((s.filter (fun i => r i ≠ k)).card : ℝ) ≤ ∑ i ∈ s, ((k : ℝ) - r i) := by
  have h : (∑ i ∈ s, if r i ≠ k then (1:ℝ) else 0) =
      ((s.filter (fun i => r i ≠ k)).card : ℝ) := by
    rw [← sum_filter]; simp
  rw [← h]
  refine sum_le_sum fun i hi => ?_
  have hu := hr i hi
  split
  · rename_i hne
    have hh : r i + 1 ≤ k := by omega
    have hcast : (r i : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hh
    linarith
  · rename_i heq
    simp [not_ne_iff.mp heq]

end Indicios

/-!
# Enunciado original, sin premisas de regularidad adicionales.
Una palabra de parejas representa los dos instantes simultáneamente.
-/
noncomputable section
namespace Indicios
open Finset
abbrev Letters (q : ℕ) := Fin q
abbrev Word (n q : ℕ) := Fin n → Letters q
abbrev Movie (n q : ℕ) := Fin n → Letters q × Letters q
abbrev Kernel (q : ℕ) := Letters q → Letters q → ℝ
variable {n q : ℕ}

structure Admissible (K : Kernel q) : Prop where
  prime : q.Prime
  symm : ∀ i j, K i j = K j i
  positive : ∀ i j, 0 < K i j
  stochastic : ∀ i, ∑ j, K i j = 1
  definite : ∀ g : Letters q → ℝ, (∃ i, g i ≠ 0) →
    0 < ∑ i, ∑ j, g i * K i j * g j

def pairLaw (K : Kernel q) (ab : Letters q × Letters q) := K ab.1 ab.2 / q
def baseLaw (q : ℕ) (_ : Letters q × Letters q) : ℝ := (1 / q)^2

def act (F : Equiv.Perm (Word n q)) (z : Movie n q) : Movie n q :=
  fun i => (F (fun j => (z j).1) i, F (fun j => (z j).2) i)

def both (F : Equiv.Perm (Word n q)) : Equiv.Perm (Movie n q) where
  toFun := act F
  invFun := act F.symm
  left_inv := by intro z; funext i; simp [act]
  right_inv := by intro z; funext i; simp [act]

def joint (n : ℕ) (K : Kernel q) : Movie n q → ℝ :=
  tensor (fun _ => pairLaw K)

def coded (K : Kernel q) (F : Equiv.Perm (Word n q)) (z : Movie n q) :=
  joint n K ((both F).symm z)

/-- Como las dos fotografías son uniformes, su producto tiene masa q^(-2n). -/
def wholeInfo (n : ℕ) (K : Kernel q) :=
  KL (joint n K) (tensor (fun _ => baseLaw q))

def budget (K : Kernel q) (F : Equiv.Perm (Word n q)) :=
  wholeInfo n K - ∑ i, KL (marg (coded K F) i) (baseLaw q)

/-- Distancia de Hamming *total* promediada en la foto inicial. -/
def errors (F : Equiv.Perm (Word n q)) (π : Equiv.Perm (Fin n))
    (σ : Fin n → Equiv.Perm (Letters q)) : ℝ :=
  (∑ x : Word n q, ∑ i, if F x i = σ i (x (π i)) then (0:ℝ) else 1) / (q : ℝ)^n

/-- El mínimo finito se escribe con testigos. Se ha cancelado n en ambos lados. -/
def Stable (K : Kernel q) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ), 0 < n → ∀ F : Equiv.Perm (Word n q),
    ∃ (π : Equiv.Perm (Fin n)) (σ : Fin n → Equiv.Perm (Letters q)),
      c * errors F π σ ≤ budget K F

def Conjecture : Prop :=
  ∀ {q : ℕ} (K : Kernel q), Admissible K → Stable K

theorem pair_pos {K : Kernel q} (hK : Admissible K) : PosLaw (pairLaw K) := by
  have hq : (0:ℝ) < q := by exact_mod_cast hK.prime.pos
  constructor
  · exact fun x => div_pos (hK.positive _ _) hq
  · rw [Fintype.sum_prod_type]
    unfold pairLaw
    simp only [← sum_div, hK.stochastic, sum_const, card_univ, Fintype.card_fin,
      Letters, nsmul_eq_mul, mul_one]
    exact div_self hq.ne'

theorem base_pos (hq : q.Prime) : PosLaw (baseLaw q) := by
  have hh : (0:ℝ) < q := by exact_mod_cast hq.pos
  constructor
  · intro x; unfold baseLaw; positivity
  · simp [baseLaw, Letters, Fintype.card_prod]
    field_simp
    ring

theorem coded_pos {K : Kernel q} (hK : Admissible K) (F : Equiv.Perm (Word n q)) :
    PosLaw (coded K F) := by
  have h : PosLaw (joint n K) := posTensor (fun _ => pair_pos hK)
  exact ⟨fun z => h.1 _, ((both F).symm.sum_comp (joint n K)).trans h.2⟩

theorem budget_eq_loss {K : Kernel q} (hK : Admissible K) (F : Equiv.Perm (Word n q)) :
    budget K F = loss (coded K F) := by
  have h : wholeInfo n K = KL (coded K F) (tensor (fun _ => baseLaw q)) := by
    unfold wholeInfo KL coded
    symm
    exact (both F).symm.sum_comp
      (fun z => joint n K z * Real.log (joint n K z / tensor (fun _ => baseLaw q) z))
  unfold budget
  rw [h, KL_tensor (coded_pos hK F) (fun _ => base_pos hK.prime)]
  exact add_sub_cancel_right _ _

theorem budget_nonneg {K : Kernel q} (hK : Admissible K) (F : Equiv.Perm (Word n q)) :
    0 ≤ budget K F := by
  rw [budget_eq_loss hK F]
  exact loss_nonneg (coded_pos hK F)

/-- La versión a una pieza no necesita una cota externa. -/
theorem one_piece {K : Kernel q} (hK : Admissible K)
    (F : Equiv.Perm (Word 1 q)) (c : ℝ) :
    ∃ (π : Equiv.Perm (Fin 1)) (σ : Fin 1 → Equiv.Perm (Letters q)),
      c * errors F π σ ≤ budget K F := by
  let e : Word 1 q ≃ Letters q :=
    ⟨fun x => x 0, fun a _ => a,
      fun x => funext fun i => congrArg x (Subsingleton.elim _ _),
      fun _ => rfl⟩
  refine ⟨Equiv.refl _, fun _ => (e.symm.trans F).trans e, ?_⟩
  have hh (x : Word 1 q) (i : Fin 1) :
      F x i = ((e.symm.trans F).trans e) (x ((Equiv.refl _) i)) := by
    have he : i = 0 := Subsingleton.elim .. 
    rw [he]
    change F x 0 = F (e.symm (e x)) 0
    rw [e.symm_apply_apply]
  simpa [errors, hh] using budget_nonneg hK F

end Indicios
end

end

section


noncomputable section
open Finset
namespace Indicios
variable {n q : ℕ}

def miss (F : Equiv.Perm (Word n q)) (i j : Fin n) (σ : Equiv.Perm (Letters q))
    (x : Word n q) : ℝ := if F x i = σ (x j) then 0 else 1

def rowErr (F : Equiv.Perm (Word n q)) (i j : Fin n) (σ : Equiv.Perm (Letters q)) :=
  (∑ x, miss F i j σ x) / (q:ℝ)^n

theorem noFixed (hq : 1 < q) (a : Fin q) : finRotate q a ≠ a := by
  cases q with
  | zero => omega
  | succ m =>
    intro ha
    have hh := congrArg Fin.val ha
    rw [finRotate_succ_apply, Fin.val_add_one] at hh
    split at hh
    · rename_i him
      rw [him, Fin.val_last] at hh
      omega
    · omega

/-- Una rotación de un símbolo de salida empareja configuraciones. En
cada par, dos filas distintas que eligen la misma entrada fallan al menos
una vez entre sus cuatro predicciones. -/
theorem collision (hq : 1 < q) (F : Equiv.Perm (Word n q)) (i k j : Fin n)
    (hik : i ≠ k) (s t : Equiv.Perm (Letters q)) :
    1 ≤ 2*(rowErr F i j s + rowErr F k j t) := by
  let u (l : Fin n) : Equiv.Perm (Letters q) := if l = k then finRotate q else Equiv.refl _
  let e : Equiv.Perm (Word n q) := Equiv.piCongrRight u
  let r := (F.trans e).trans F.symm
  have law (x) (l : Fin n) : F (r x) l = u l (F x l) := by
    change F (F.symm (e (F x))) l = _
    rw [F.apply_symm_apply]
    rfl
  have stay (x) : F (r x) i = F x i := by rw [law]; simp [u,hik]
  have changeK (x) : F (r x) k ≠ F x k := by
    rw [law]; simpa [u] using noFixed hq (F x k)
  let f := fun x => miss F i j s x + miss F k j t x
  have each (x) : 1 ≤ f x + f (r x) := by
    have imp (a : F x i = s (x j)) (b : F x k = t (x j))
        (c : F (r x) i = s (r x j)) (d : F (r x) k = t (r x j)) : False := by
      have eq : r x j = x j := s.injective (c.symm.trans ((stay x).trans a))
      exact changeK x (d.trans ((congrArg t eq).trans b.symm))
    simp only [f, miss]
    split_ifs with a b c d <;> norm_num
    exact imp a b c d
  have hh := sum_le_sum (s := univ) fun x _ => each x
  rw [sum_add_distrib, r.sum_comp f] at hh
  dsimp only [f] at hh
  rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one] at hh
  have card : (Fintype.card (Word n q) : ℝ) = (q:ℝ)^n := by
    simp [Word, Letters, Fintype.card_fun]
  rw [card] at hh
  have hqp : 0 < (q:ℝ)^n := by
    have : (0:ℝ) < q := by exact_mod_cast (show 0 < q by omega)
    positivity
  unfold rowErr
  rw [← add_div, ← mul_div_assoc, le_div_iff₀ hqp]
  linarith

theorem extendGood {ι : Type*} [Finite ι] (good : ι → Prop) (j : ι → ι)
    (hinj : ∀ i k, good i → good k → j i = j k → i = k) :
    ∃ e : Equiv.Perm ι, ∀ i, good i → e i = j i := by
  classical
  let f : {i // good i} → ι := fun i => j i
  have hi : Function.Injective f := by
    intro i k h
    exact Subtype.ext (hinj _ _ i.property k.property h)
  let z := Equiv.ofInjective f hi
  refine ⟨z.extendSubtype, ?_⟩
  intro i hg
  have h0 : (Equiv.sumCompl good).symm i = Sum.inl ⟨i,hg⟩ := by
    apply (Equiv.sumCompl good).injective
    rw [Equiv.apply_symm_apply]
    rfl
  change (Equiv.sumCompl _) ((z.sumCongr z.toCompl) ((Equiv.sumCompl good).symm i)) = j i
  rw [h0]
  rfl

theorem row_le_one (hq : 1 < q) (F : Equiv.Perm (Word n q)) (i j : Fin n)
    (s : Equiv.Perm (Letters q)) : rowErr F i j s ≤ 1 := by
  have hq' : (0:ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have h : ∀ x, miss F i j s x ≤ 1 := by
    intro x; unfold miss; split <;> norm_num
  unfold rowErr
  rw [div_le_iff₀ (by positivity : 0 < (q:ℝ)^n)]
  simpa [Word,Letters,Fintype.card_fun] using
    (sum_le_sum (s := univ) (fun x _ => h x))

theorem fill_matching (hq : 1 < q) (F : Equiv.Perm (Word n q)) (a : ℝ) (ha : a < 1/4)
    (j : Fin n → Fin n) (s : Fin n → Equiv.Perm (Letters q)) :
    let e i := rowErr F i (j i) (s i)
    ∃ π : Equiv.Perm (Fin n), errors F π s ≤
      ((univ.filter fun i => ¬ e i ≤ a).card:ℝ) + ∑ i ∈ univ.filter (fun i => e i ≤ a), e i := by
  intro e
  have hi : ∀ i k, e i ≤ a → e k ≤ a → j i = j k → i = k := by
    intro i k h1 h2 hj
    by_contra hk
    have h := collision hq F i k (j k) hk (s i) (s k)
    unfold e at h1 h2
    rw [hj] at h1
    linarith
  obtain ⟨π, hπ⟩ := extendGood (fun i => e i ≤ a) j hi
  refine ⟨π, ?_⟩
  have hcost : errors F π s = ∑ i, rowErr F i (π i) (s i) := by
    unfold errors rowErr miss
    rw [sum_comm, sum_div]
  rw [hcost, ← sum_filter_add_sum_filter_not univ (fun i => e i ≤ a), add_comm]
  apply add_le_add
  · have h := sum_le_sum (s := univ.filter (fun i => ¬ e i ≤ a))
      (fun i _ => row_le_one hq F i (π i) (s i))
    simpa using h
  · exact sum_le_sum (fun i hi' => by rw [hπ i (mem_filter.mp hi').2])

end Indicios
end

/-!
# Reducción al problema local y al recuento de filas dudosas
Las condiciones de esta equivalencia se mantienen como Prop y no como axiomas.
-/
noncomputable section
open Finset
namespace Indicios
variable {n q : ℕ}

def SelectsBest (F : Equiv.Perm (Word n q)) (j : Fin n → Fin n)
    (s : Fin n → Equiv.Perm (Letters q)) : Prop :=
  ∀ i k t, rowErr F i (j i) (s i) ≤ rowErr F i k t

theorem best_exists (F : Equiv.Perm (Word n q)) :
    ∃ j s, SelectsBest F j s := by
  classical
  have h : ∀ i : Fin n, ∃ z : Fin n × Equiv.Perm (Letters q),
      ∀ y : Fin n × Equiv.Perm (Letters q), rowErr F i z.1 z.2 ≤ rowErr F i y.1 y.2 := by
    intro i
    let w : Fin n × Equiv.Perm (Letters q) := (i,Equiv.refl _)
    obtain ⟨z,_,hz⟩ := exists_min_image univ (fun y : Fin n × Equiv.Perm (Letters q) =>
      rowErr F i y.1 y.2) ⟨w,mem_univ _⟩
    exact ⟨z,fun y => hz y (mem_univ _)⟩
  choose w hw using h
  exact ⟨fun i => (w i).1, fun i => (w i).2, fun i k t => hw i (k,t)⟩

def NearBound (K : Kernel q) (a : ℝ) : Prop :=
  ∃ b : ℝ, 0 < b ∧ ∀ (n : ℕ), 0 < n → ∀ (F : Equiv.Perm (Word n q)) j s,
    SelectsBest F j s →
    let e i := rowErr F i (j i) (s i)
    b * (∑ i ∈ univ.filter (fun i => e i ≤ a), e i) ≤ budget K F

def FarBound (K : Kernel q) (a : ℝ) : Prop :=
  ∃ b : ℝ, 0 < b ∧ ∀ (n : ℕ), 0 < n → ∀ (F : Equiv.Perm (Word n q)) j s,
    SelectsBest F j s →
    let e i := rowErr F i (j i) (s i)
    b * ((univ.filter (fun i => ¬ e i ≤ a)).card : ℝ) ≤ budget K F

theorem stable_of_two_bounds {K : Kernel q} (hk : Admissible K) {a : ℝ}
    (ha : a < 1/4) (hnear : NearBound K a) (hfar : FarBound K a) : Stable K := by
  obtain ⟨b,hb,H⟩ := hnear
  obtain ⟨c,hc,G⟩ := hfar
  refine ⟨b*c/(b+c), by positivity, ?_⟩
  intro n hn F
  obtain ⟨j,s,hs⟩ := best_exists F
  obtain ⟨π,hπ⟩ := fill_matching hk.prime.one_lt F a ha j s
  exact ⟨π,s,reduce_scale hb hc (H n hn F j s hs) (G n hn F j s hs) hπ⟩

theorem row_nonneg (F : Equiv.Perm (Word n q)) (i j : Fin n) (s : Equiv.Perm (Letters q)) :
    0 ≤ rowErr F i j s := by
  unfold rowErr
  refine div_nonneg (sum_nonneg fun x _ => ?_) (by positivity)
  unfold miss
  split <;> norm_num

theorem best_sum_le (F : Equiv.Perm (Word n q)) {j s} (hs : SelectsBest F j s)
    (π : Equiv.Perm (Fin n)) (σ : Fin n → Equiv.Perm (Letters q)) :
    (∑ i, rowErr F i (j i) (s i)) ≤ errors F π σ := by
  have hcost : errors F π σ = ∑ i, rowErr F i (π i) (σ i) := by
    unfold errors rowErr miss
    rw [sum_comm, sum_div]
  rw [hcost]
  exact sum_le_sum fun i _ => hs i _ _

/-- Equivalencia para un umbral fijo. El recíproco usa la misma
constante multiplicada por a en las filas que quedan fuera. -/
theorem split_iff {K : Kernel q} (hk : Admissible K) {a : ℝ}
    (ha : 0 < a) (ha' : a < 1/4) :
    Stable K ↔ NearBound K a ∧ FarBound K a := by
  refine ⟨?_, fun h => stable_of_two_bounds hk ha' h.1 h.2⟩
  rintro ⟨c,hc,H⟩
  constructor
  · refine ⟨c,hc,?_⟩
    intro n hn F j s hs e
    obtain ⟨π,σ,hπ⟩ := H n hn F
    have he : (∑ i ∈ univ.filter (fun i => e i ≤ a), e i) ≤ ∑ i, e i :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun i _ _ => row_nonneg F i _ _)
    exact le_trans (mul_le_mul_of_nonneg_left (he.trans (best_sum_le F hs π σ)) hc.le) hπ
  · refine ⟨c*a, mul_pos hc ha, ?_⟩
    intro n hn F j s hs e
    obtain ⟨π,σ,hπ⟩ := H n hn F
    let t := univ.filter (fun i => ¬ e i ≤ a)
    have he : (∑ i ∈ t, a) ≤ ∑ i, e i := by
      apply le_trans (b := ∑ i ∈ t, e i)
      · exact sum_le_sum fun i hi => le_of_not_ge (mem_filter.mp hi).2
      · exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun i _ _ => row_nonneg F i _ _)
    have hb := le_trans (mul_le_mul_of_nonneg_left (he.trans (best_sum_le F hs π σ)) hc.le) hπ
    rw [sum_const,nsmul_eq_mul] at hb
    change c * a * (t.card : ℝ) ≤ _
    rw [mul_assoc, mul_comm a]
    exact hb

end Indicios
end

/-! # Control del cuarto momento sin dependencia en el número de coordenadas. -/
noncomputable section
open Finset
namespace Indicios
variable {A B : Type*} [Fintype A] [Fintype B]

def mv (K : A → A → ℝ) (f : A → ℝ) (x : A) : ℝ := ∑ y, K x y * f y

/-- Contracción de L² a L⁴, en la medida uniforme. -/
def HC (K : A → A → ℝ) : Prop :=
  ∀ f : A → ℝ, (Fintype.card A : ℝ) * ∑ x, (mv K f x)^4 ≤ (∑ x, (f x)^2)^2

theorem hc_cross {L : B → B → ℝ} (hL : HC L) (f g : B → ℝ) :
    (Fintype.card B : ℝ) * (∑ y, (mv L f y)^2 * (mv L g y)^2) ≤
      (∑ y, (f y)^2) * (∑ y, (g y)^2) := by
  have h := sum_mul_sq_le_sq_mul_sq (univ : Finset B)
    (fun y => (mv L f y)^2) (fun y => (mv L g y)^2)
  simp only [← pow_mul, show 2*2 = 4 by rfl] at h
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow]
  calc
    _ ≤ (Fintype.card B : ℝ)^2 * ((∑ y, mv L f y ^ 4) * ∑ y, mv L g y ^ 4) :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ = ((Fintype.card B : ℝ) * (∑ y, mv L f y ^ 4)) *
        ((Fintype.card B : ℝ) * (∑ y, mv L g y ^ 4)) := by ring
    _ ≤ _ := by
      rw [mul_pow]
      exact mul_le_mul (hL f) (hL g) (by positivity) (by positivity)

def parallelK (K : A → A → ℝ) (L : B → B → ℝ) (x y : A × B) :=
  K x.1 y.1 * L x.2 y.2

theorem hc_tensor {K : A → A → ℝ} {L : B → B → ℝ} (hK : HC K) (hL : HC L) :
    HC (parallelK K L) := by
  intro f
  let g (x : A) (y : B) := f (x,y)
  let v (b : B) (x : A) := mv L (g x) b
  have hmv (a : A) (b : B) : mv (parallelK K L) f (a,b) = mv K (v b) a := by
    unfold mv
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl ?_
    intro x _
    unfold v mv g
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => by simp [parallelK, mul_assoc]
  rw [Fintype.card_prod, Nat.cast_mul, mul_comm (Fintype.card A : ℝ), mul_assoc,
    Fintype.sum_prod_type_right, Fintype.sum_prod_type]
  simp_rw [hmv]
  have h1 := sum_le_sum (s := (univ : Finset B)) (fun b _ => hK (v b))
  rw [← mul_sum] at h1
  refine le_trans (mul_le_mul_of_nonneg_left h1 (by positivity)) ?_
  have expand (p : A → ℝ) :
      (∑ x, p x)^2 = ∑ x, ∑ z, p x * p z := by
    rw [sq, sum_mul]
    simp_rw [mul_sum]
  simp_rw [expand]
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [sum_comm, mul_sum]
  exact sum_le_sum fun z _ => hc_cross hL (g x) (g z)

theorem hc_equiv {K : A → A → ℝ} {L : B → B → ℝ} (e : A ≃ B)
    (he : ∀ x y, L (e x) (e y) = K x y) (hK : HC K) : HC L := by
  intro f
  have key (x) : mv L f (e x) = mv K (fun z => f (e z)) x := by
    unfold mv
    rw [← e.sum_comp]
    simp_rw [he]
  rw [← Fintype.card_congr e,
    ← e.sum_comp (fun x => (mv L f x)^4), ← e.sum_comp (fun x => (f x)^2)]
  simp_rw [key]
  exact hK _

def prodK (K : A → A → ℝ) (n : ℕ) (x y : Fin n → A) : ℝ :=
  ∏ i, K (x i) (y i)

theorem hc_all {K : A → A → ℝ} (hK : HC K) (n : ℕ) : HC (prodK K n) := by
  induction n with
  | zero =>
    intro f
    simp [mv, prodK, Fintype.card_fun, ← pow_mul]
  | succ n ih =>
    let e : A × (Fin n → A) ≃ (Fin (n+1) → A) := Fin.consEquiv (fun _ => A)
    apply hc_equiv e _ (hc_tensor hK ih)
    intro x y
    simp [e, prodK, parallelK, Fin.prod_univ_succ]

/-- Una perturbación acotada por 1 sobre m palabras tiene energía
suavizada al cuadrado a lo sumo m³/N. Para e=m/N esto da e^(3/2). -/
theorem rare_smoothing {K : A → A → ℝ} (hK : HC K)
    (hs : ∀ x y, K x y = K y x) (f : A → ℝ) (s : Finset A)
    (hz : ∀ i ∉ s, f i = 0) (hb : ∀ i, f i ^ 2 ≤ 1) :
    (Fintype.card A : ℝ) * (∑ x, (mv K f x)^2)^2 ≤ (s.card : ℝ)^3 := by
  let g := mv K f
  let U := ∑ i, g i ^ 2
  have id : U = ∑ i ∈ s, f i * mv K g i := by
    have hall : (∑ i, f i * mv K g i) = ∑ i ∈ s, f i * mv K g i :=
      (sum_subset (subset_univ s) (fun i _ hi => by simp [hz i hi])).symm
    rw [← hall]
    unfold U
    simp_rw [mv, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    calc
      g i ^ 2 = (∑ j, K i j * f j) * g i := sq _
      _ = _ := by
        rw [sum_mul]
        exact sum_congr rfl fun j _ => by rw [hs i j]; ring
  have h1 : U^2 ≤ (s.card:ℝ) * ∑ i ∈ s, mv K g i ^ 2 := by
    rw [id]
    have h := sum_mul_sq_le_sq_mul_sq s f (mv K g)
    refine h.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    simpa using sum_le_sum (s := s) (fun i _ => hb i)
  have h2 : (∑ i ∈ s, mv K g i ^ 2)^2 ≤ (s.card:ℝ) * ∑ i, mv K g i ^ 4 := by
    have h := sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) (fun i => (mv K g i)^2)
    simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one, ← pow_mul,
      show 2*2 = 4 by rfl] at h
    exact h.trans (mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg (subset_univ s) (by intros; positivity)) (by positivity))
  change (Fintype.card A : ℝ) * U^2 ≤ _
  by_cases hu : U = 0
  · simp [hu]
  apply le_of_mul_le_mul_right _ (sq_pos_of_ne_zero hu)
  calc
    _ = (Fintype.card A : ℝ) * (U^2)^2 := by ring
    _ ≤ (Fintype.card A : ℝ) * ((s.card : ℝ) * ∑ i ∈ s, mv K g i ^ 2)^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h1 2) (by positivity)
    _ ≤ (Fintype.card A : ℝ) * ((s.card:ℝ)^2 * ((s.card:ℝ) * ∑ i, mv K g i ^ 4)) := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (by positivity)) (by positivity)
    _ = (s.card:ℝ)^3 * ((Fintype.card A : ℝ) * ∑ i, mv K g i ^ 4) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hK g) (by positivity)

end Indicios
end

/-! # Control cuantitativo del término que queda después de cancelar por bloques -/
noncomputable section
namespace Indicios
open Finset

/-- Control de la segunda derivada en todo el segmento entre a e y. -/
def Curvature (q δ a y : ℝ) : Prop :=
  ∀ z ∈ Set.uIcc a y, 0 < z ∧ |z⁻¹ - q| ≤ δ

def phi (y : ℝ) := y * Real.log y
def slopePhi (a : ℝ) := Real.log a + 1

theorem entropyTaylor {a y q δ : ℝ} (hd : 0 ≤ δ) (h : Curvature q δ a y) :
    |phi y - phi a - slopePhi a * (y-a) - q/2 * (y-a)^2| ≤ δ * (y-a)^2 := by
  let f (x : ℝ) := phi x - phi a - slopePhi a * (x-a) - q/2 * (x-a)^2
  let g (x : ℝ) := Real.log x - q*x
  let s := Set.uIcc a y
  have cs : Convex ℝ s := convex_uIcc a y
  have ha : a ∈ s := Set.left_mem_uIcc
  have hy : y ∈ s := Set.right_mem_uIcc
  have dg (x : ℝ) (hx : x ∈ s) : HasDerivWithinAt g (x⁻¹ - q) s x := by
    apply HasDerivAt.hasDerivWithinAt
    simpa only [mul_one] using (Real.hasDerivAt_log (h x hx).1.ne').sub
      ((hasDerivAt_id' x).const_mul q)
  have df (x : ℝ) (hx : x ∈ s) : HasDerivWithinAt f (g x - g a) s x := by
    have hp := (h x hx).1.ne'
    have hi := hasDerivAt_id' x
    have h1 := ((hi.mul (Real.hasDerivAt_log hp)).sub_const (phi a)).sub
      ((hi.sub_const a).const_mul (slopePhi a))
    have h2 := h1.sub (((hi.sub_const a).pow 2).const_mul (q/2))
    apply HasDerivAt.hasDerivWithinAt
    convert h2 using 1
    simp [g, slopePhi, hp]
    ring
  have b (x : ℝ) (hx : x ∈ s) : ‖g x - g a‖ ≤ δ * |y-a| := by
    have hb (z) (hz : z ∈ s) : ‖z⁻¹ - q‖ ≤ δ := by
      rw [Real.norm_eq_abs]
      exact (h z hz).2
    refine (cs.norm_image_sub_le_of_norm_hasDerivWithin_le dg hb ha hx).trans ?_
    rw [Real.norm_eq_abs]
    apply mul_le_mul_of_nonneg_left _ hd
    rcases Set.mem_uIcc.mp hx with h'|h'
    · rw [abs_of_nonneg (sub_nonneg.mpr h'.1), abs_of_nonneg (sub_nonneg.mpr (h'.1.trans h'.2))]
      exact sub_le_sub_right h'.2 _
    · rw [abs_of_nonpos (sub_nonpos.mpr h'.2), abs_of_nonpos (sub_nonpos.mpr (h'.1.trans h'.2))]
      linarith [h'.1]
  have hb := cs.norm_image_sub_le_of_norm_hasDerivWithin_le df b ha hy
  rw [Real.norm_eq_abs, Real.norm_eq_abs, mul_assoc, ← sq, sq_abs] at hb
  simpa [f] using hb

theorem blockEstimate {Ω Z : Type*} [Fintype Ω] [Fintype Z] [DecidableEq Z]
    (b : Ω → Z) (P Q : Ω → ℝ) (a : Z → ℝ) {q δ : ℝ} (hd : 0 ≤ δ)
    (h : ∀ z, (∑ x, if b x = z then P x else 0) =
              ∑ x, if b x = z then Q x else 0)
    (hp : ∀ x, Curvature q δ (a (b x)) (P x))
    (hq : ∀ x, Curvature q δ (a (b x)) (Q x)) :
    |(∑ x, phi (P x)) - (∑ x, phi (Q x)) -
       q/2 * ((∑ x, (P x - a (b x))^2) - ∑ x, (Q x - a (b x))^2)| ≤
      δ * ((∑ x, (P x - a (b x))^2) + ∑ x, (Q x - a (b x))^2) := by
  have H := cancelLinear b P Q a phi slopePhi (q/2) h
  dsimp only at H
  rw [H, add_sub_cancel_left, ← sum_add_distrib, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
  rw [mul_add]
  exact (abs_sub _ _).trans (add_le_add (entropyTaylor hd (hp x)) (entropyTaylor hd (hq x)))

end Indicios
end

end

section


/-! # Cuarto momento para una transición próxima al promedio -/
noncomputable section
namespace Indicios
open Finset
variable {A : Type*} [Fintype A] [Nonempty A]

private theorem centered_fourth {N m h w : ℝ} (hn : 0 < N) (hw : 0 ≤ w)
    (hb : 8*N*h^2 ≤ w) :
    N^2*(m+h)^4 ≤ (w+N*m^2)^2 + (4*N^2*m^3)*h := by
  have h1 := mul_le_mul_of_nonneg_left hb (show 0 ≤ N*m^2 by positivity)
  have h2 := pow_le_pow_left₀ (by positivity) hb 2
  have h3 := sq_nonneg (N*h*(m-h))
  nlinarith only [h1,h2,h3,sq_nonneg (N*h^2),mul_nonneg (mul_nonneg hn.le (sq_nonneg m)) hw]

/-- Una condición suficiente explícita sobre las filas del canal.
La dimensión del producto no interviene en la condición. -/
theorem hc_flat (K : A → A → ℝ) (hr : ∀ i, ∑ j, K i j = 1)
    (hc : ∀ j, ∑ i, K i j = 1)
    (hflat : ∀ i, 8*(Fintype.card A : ℝ) *
      (∑ j, (K i j - (Fintype.card A : ℝ)⁻¹)^2) ≤ 1) : HC K := by
  intro f
  let N : ℝ := Fintype.card A
  have hn : 0 < N := by unfold N; positivity
  let m := (∑ j, f j) / N
  let g (j) := f j - m
  let w := ∑ j, (g j)^2
  have hw : 0 ≤ w := by unfold w; positivity
  let h (i) := mv K f i - m
  have hmean : (∑ j, f j) = N*m := (mul_div_cancel₀ _ hn.ne').symm
  have hg : (∑ j, g j) = 0 := by
    unfold g
    rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, hmean]
    exact sub_self _
  have hh : (∑ i, h i) = 0 := by
    unfold h mv
    rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, sum_comm]
    simp_rw [← sum_mul,hc,one_mul]
    exact sub_eq_zero.mpr hmean
  have hv : w + N*m^2 = ∑ j, (f j)^2 := by
    have hz (j) : (f j)^2 = (g j)^2 + (2*m)*g j + m^2 := by unfold g; ring
    simp_rw [hz, sum_add_distrib, ← mul_sum, hg, mul_zero, add_zero, sum_const, card_univ,
      nsmul_eq_mul]
    rfl
  have hbound (i) : 8*N*(h i)^2 ≤ w := by
    have he : h i = ∑ j, (K i j - N⁻¹)*g j := by
      simp_rw [sub_mul, sum_sub_distrib, ← mul_sum, hg, mul_zero, sub_zero]
      simp_rw [g, mul_sub, sum_sub_distrib, ← sum_mul, hr, one_mul]
      rfl
    rw [he]
    have hh' := sum_mul_sq_le_sq_mul_sq univ (fun j => K i j - N⁻¹) g
    refine (mul_le_mul_of_nonneg_left hh' (by positivity : 0 ≤ 8*N)).trans ?_
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right (hflat i) hw).trans (one_mul _).le
  have h1 (i) : N^2 * (mv K f i)^4 ≤ (w+N*m^2)^2 + (4*N^2*m^3)*h i := by
    have he : mv K f i = m + h i := by unfold h; ring
    rw [he]
    exact centered_fourth hn hw (hbound i)
  have hsum := sum_le_sum (s := univ) (fun i _ => h1 i)
  rw [← mul_sum, sum_add_distrib, ← mul_sum, hh, mul_zero, add_zero, sum_const, card_univ,
    nsmul_eq_mul, hv, sq N, mul_assoc] at hsum
  exact le_of_mul_le_mul_left hsum hn

/-- Cota uniforme de soporte pequeño tras n productos de la misma transición. -/
theorem flat_product_bound (K : A → A → ℝ) (hr : ∀ i, ∑ j, K i j = 1)
    (hs : ∀ i j, K i j = K j i)
    (hflat : ∀ i, 8*(Fintype.card A : ℝ) *
      (∑ j, (K i j - (Fintype.card A : ℝ)⁻¹)^2) ≤ 1)
    (n : ℕ) (f : (Fin n → A) → ℝ) (s : Finset (Fin n → A))
    (hz : ∀ i ∉ s, f i = 0) (hb : ∀ i, f i ^ 2 ≤ 1) :
    (Fintype.card A : ℝ)^n * (∑ x, (mv (prodK K n) f x)^2)^2 ≤ (s.card : ℝ)^3 := by
  have hc (j) : ∑ i, K i j = 1 := by
    exact (sum_congr rfl fun i _ => hs i j).trans (hr j)
  have hsym (x y : Fin n → A) : prodK K n x y = prodK K n y x :=
    prod_congr rfl fun i _ => hs _ _
  simpa only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow] using
    rare_smoothing (hc_all (hc_flat K hr hc hflat) n) hsym f s hz hb

end Indicios
end

/-! # Mezcla uniforme mediante cuadrados sucesivos, sin diagonalización -/
noncomputable section
namespace Indicios
open Finset
variable {A : Type*} [Fintype A]

def twice (K : A → A → ℝ) (i j : A) := ∑ k, K i k * K k j

structure Channel (K : A → A → ℝ) (δ : ℝ) : Prop where
  positive : 0 < δ
  floor : ∀ i j, δ ≤ K i j
  rows : ∀ i, ∑ j, K i j = 1
  symm : ∀ i j, K i j = K j i

variable {K : A → A → ℝ} {δ : ℝ}

theorem Channel.col (H : Channel K δ) (j) : ∑ i, K i j = 1 :=
  (sum_congr rfl fun i _ => H.symm i j).trans (H.rows j)

theorem Channel.square (H : Channel K δ) : Channel (twice K) δ where
  positive := H.positive
  floor i j := by
    have hs := sum_le_sum (s := univ) (fun k _ =>
      mul_le_mul_of_nonneg_left (H.floor k j) (H.positive.le.trans (H.floor i k)))
    rwa [← sum_mul, H.rows, one_mul] at hs
  rows i := by
    unfold twice
    rw [sum_comm]
    simp_rw [← mul_sum, H.rows, mul_one, H.rows]
  symm i j := sum_congr rfl fun k _ => by rw [H.symm i k,H.symm k j,mul_comm]

def powerTwo (K : A → A → ℝ) : ℕ → A → A → ℝ
  | 0 => K
  | n+1 => twice (powerTwo K n)

theorem Channel.iter (H : Channel K δ) (n) : Channel (powerTwo K n) δ := by
  induction n with
  | zero => exact H
  | succ n ih => exact ih.square

variable [Nonempty A]

theorem Channel.factor (H : Channel K δ) :
    0 ≤ 1 - (Fintype.card A : ℝ)*δ ∧ 1 - (Fintype.card A : ℝ)*δ < 1 := by
  obtain ⟨i⟩ := ‹Nonempty A›
  have hh := sum_le_sum (s := univ) (fun j _ => H.floor i j)
  rw [sum_const, card_univ, nsmul_eq_mul, H.rows] at hh
  have hp := H.positive
  exact ⟨sub_nonneg.mpr hh, sub_lt_self 1 (by positivity)⟩

theorem Channel.mix (H : Channel K δ) (n : ℕ) (i j : A) :
    |powerTwo K n i j - (Fintype.card A : ℝ)⁻¹| ≤
      (1 - (Fintype.card A : ℝ)*δ)^n := by
  let N : ℝ := Fintype.card A
  have hn : 1 ≤ N := by
    unfold N
    exact_mod_cast (show 1 ≤ Fintype.card A from Fintype.card_pos)
  have hp : 0 < N := lt_of_lt_of_le zero_lt_one hn
  induction n generalizing i j with
  | zero =>
    have h1 := single_le_sum (f := K i) (fun k _ => H.positive.le.trans (H.floor i k)) (mem_univ j)
    rw [H.rows] at h1
    have h2 := H.positive.le.trans (H.floor i j)
    change |K i j - N⁻¹| ≤ _
    rw [pow_zero, abs_le]
    constructor <;> linarith [inv_le_one_of_one_le₀ hn, inv_pos.mpr hp]
  | succ n ih =>
    let L := powerTwo K n
    have C : Channel L δ := H.iter n
    have hsum : ∑ k, (L i k - δ) = 1 - N*δ := by
      rw [sum_sub_distrib, C.rows, sum_const, card_univ, nsmul_eq_mul]
    have eq : twice L i j - N⁻¹ =
        ∑ k, (L i k - δ) * (L k j - N⁻¹) := by
      simp only [sub_mul, mul_sub, sum_sub_distrib, ← sum_mul, ← mul_sum, C.rows,
        C.col, sum_const, card_univ, nsmul_eq_mul, twice]
      have e : (Fintype.card A : ℝ)*δ*N⁻¹ = δ := by
        change N*δ*N⁻¹ = δ
        rw [mul_comm N δ,mul_assoc,mul_inv_cancel₀ hp.ne',mul_one]
      rw [e]
      ring
    change |twice L i j - N⁻¹| ≤ (1-N*δ)^(n+1)
    rw [eq, pow_succ', ← hsum, sum_mul, hsum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => ?_)
    have hh := sub_nonneg.mpr (C.floor i k)
    rw [abs_mul, abs_of_nonneg hh]
    exact mul_le_mul_of_nonneg_left (ih k j) hh

theorem Channel.eventually_flat (H : Channel K δ) :
    ∃ t : ℕ, ∀ i, 8*(Fintype.card A : ℝ) *
      (∑ j, (powerTwo K t i j - (Fintype.card A : ℝ)⁻¹)^2) ≤ 1 := by
  let N : ℝ := Fintype.card A
  have hn : 0 < N := by unfold N; positivity
  obtain ⟨t,ht⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < (4*N)⁻¹) H.factor.2
  refine ⟨t, fun i => ?_⟩
  have hv (j : A) : (powerTwo K t i j - N⁻¹)^2 ≤ ((4*N)⁻¹)^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ((H.mix t i j).trans ht.le) _
  refine (mul_le_mul_of_nonneg_left (sum_le_sum (s := univ) (fun j _ => hv j))
    (by positivity : 0 ≤ 8*N)).trans ?_
  rw [sum_const, card_univ, nsmul_eq_mul]
  change 8*N*(N*((4*N)⁻¹)^2) ≤ 1
  rw [inv_pow, ← mul_assoc, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg N]

end Indicios
end

/-! # Lema uniforme de perturbaciones raras. Sin premisa de hipercontractividad. -/
noncomputable section
namespace Indicios
open Finset
variable {A : Type*} [Fintype A]

theorem parallel_square (K : A → A → ℝ) (n : ℕ) :
    prodK (twice K) n = twice (prodK K n) := by
  funext x y
  unfold prodK twice
  rw [Fintype.prod_sum (fun i z => K (x i) z * K z (y i))]
  exact sum_congr rfl fun z _ => prod_mul_distrib

theorem interpolate_square (K : A → A → ℝ) (hs : ∀ i j, K i j = K j i) (f : A → ℝ) :
    (∑ x, (mv K f x)^2)^2 ≤ (∑ x, f x^2) * (∑ x, (mv (twice K) f x)^2) := by
  have h (i) : mv (twice K) f i = ∑ k, K i k * mv K f k := by
    unfold mv twice
    simp_rw [sum_mul, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun k _ => sum_congr rfl fun j _ => mul_assoc .. 
  have hh : (∑ x, f x * mv (twice K) f x) = ∑ k, (mv K f k)^2 := by
    simp_rw [h,mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun k _ => ?_
    rw [sq]
    conv_rhs => lhs; unfold mv
    rw [sum_mul]
    exact sum_congr rfl fun i _ => by rw [hs i k]; ring
  rw [← hh]
  exact sum_mul_sq_le_sq_mul_sq _ _ _

def SmoothSmall (K : A → A → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ a : ℝ, 0 < a ∧
    ∀ (n : ℕ) (s : Finset (Fin n → A)) (f : (Fin n → A) → ℝ),
    (s.card : ℝ) ≤ a * (Fintype.card A : ℝ)^n →
    (∀ i ∉ s, f i = 0) → (∀ i, f i^2 ≤ 1) →
    (∑ x, (mv (prodK K n) f x)^2) ≤ ε * s.card

theorem smooth_of_square {K : A → A → ℝ} (hs : ∀ i j, K i j = K j i)
    (hb : SmoothSmall (twice K)) : SmoothSmall K := by
  intro ε he
  obtain ⟨a,ha,H⟩ := hb (ε^2) (by positivity)
  refine ⟨a,ha,?_⟩
  intro n s f hcard hz hf
  have L := H n s f hcard hz hf
  rw [parallel_square] at L
  have hsy (x y : Fin n → A) : prodK K n x y = prodK K n y x :=
    prod_congr rfl fun i _ => hs _ _
  have h1 : (∑ i, f i ^ 2) ≤ (s.card : ℝ) := by
    have hh : (∑ i ∈ s, f i ^ 2) = ∑ i, f i ^ 2 :=
      sum_subset (subset_univ s) (fun i _ hi => by simp [hz i hi])
    rw [← hh]
    simpa using sum_le_sum (s := s) (fun x _ => hf x)
  apply le_of_sq_le_sq _ (by positivity)
  refine (interpolate_square _ hsy f).trans ?_
  exact (mul_le_mul h1 L (by positivity) (by positivity)).trans (le_of_eq (by ring))

theorem smooth_small [Nonempty A] {K : A → A → ℝ} (hr : ∀ i, ∑ j, K i j = 1)
    (hs : ∀ i j, K i j = K j i) (hp : ∀ i j, 0 < K i j) : SmoothSmall K := by
  obtain ⟨p,_,hmin⟩ := exists_min_image univ (fun p : A × A => K p.1 p.2) univ_nonempty
  have C : Channel K (K p.1 p.2) := ⟨hp _ _, fun i j => hmin (i,j) (mem_univ _), hr, hs⟩
  obtain ⟨t,ht⟩ := C.eventually_flat
  have H : SmoothSmall (powerTwo K t) := by
    intro ε he
    refine ⟨ε^2, by positivity, ?_⟩
    intro n s f hcard hz hf
    have h := flat_product_bound _ (C.iter t).rows (C.iter t).symm ht n f s hz hf
    apply le_of_sq_le_sq _ (by positivity)
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (Fintype.card A : ℝ)^n)
    refine h.trans ?_
    calc
      (s.card : ℝ)^3 = (s.card : ℝ) * (s.card : ℝ)^2 := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right hcard (sq_nonneg _)).trans (le_of_eq (by ring))
  clear ht
  induction t with
  | zero => exact H
  | succ t ih => exact ih (smooth_of_square (C.iter t).symm H)

end Indicios
end

/-! # Estimación cuadrática de la divergencia de dos leyes finitas positivas -/
noncomputable section
namespace Indicios
open Finset
variable {A : Type*} [Fintype A]

theorem hellinger_atom {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (Real.sqrt x - Real.sqrt y)^2 ≤ x * Real.log (x/y) - x + y := by
  have hs := Real.sqrt_pos.mpr hx
  have ht := Real.sqrt_pos.mpr hy
  have b := mul_le_mul_of_nonneg_left
    (log_mono_bound hs ht) hs.le
  rw [Real.log_div hs.ne' ht.ne', Real.log_sqrt hx.le, Real.log_sqrt hy.le, ← mul_assoc,
      Real.mul_self_sqrt hx.le] at b
  rw [Real.log_div hx.ne' hy.ne']
  nlinarith only [b, Real.sq_sqrt hx.le, Real.sq_sqrt hy.le]

theorem variation_KL {p r : A → ℝ} (hp : PosLaw p) (hr : PosLaw r) :
    (∑ x, |p x - r x|)^2 ≤ 4 * KL p r := by
  let u (x) := Real.sqrt (p x)
  let v (x) := Real.sqrt (r x)
  have hu (x) : (u x)^2 = p x := Real.sq_sqrt (hp.1 x).le
  have hv (x) : (v x)^2 = r x := Real.sq_sqrt (hr.1 x).le
  have h1 : (∑ x, (u x+v x)^2) ≤ 4 := by
    have b (x) : (u x + v x)^2 ≤ 2 * p x + 2 * r x := by
      nlinarith only [hu x,hv x,sq_nonneg (u x - v x)]
    have h := sum_le_sum (s := univ) (fun x _ => b x)
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, hp.2,hr.2] at h
    linarith
  have h2 : (∑ x, |u x-v x|^2) ≤ KL p r := by
    have h := sum_le_sum (s := univ) (fun x _ => hellinger_atom (hp.1 x) (hr.1 x))
    rw [sum_add_distrib, sum_sub_distrib, hp.2, hr.2, sub_add_cancel] at h
    simp_rw [sq_abs]
    exact h
  have he (x) : |p x - r x| = (u x + v x) * |u x - v x| := by
    have hh : p x - r x = (u x+v x)*(u x-v x) := by rw [← hu x,← hv x]; ring
    have hb : 0 ≤ u x + v x := add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    rw [hh,abs_mul,abs_of_nonneg hb]
  simp_rw [he]
  exact (sum_mul_sq_le_sq_mul_sq univ (fun x => u x+v x) (fun x => |u x-v x|)).trans
    (mul_le_mul h1 h2 (by positivity) (by norm_num))

/-- Estimación para cualquier observable acotado. -/
theorem observable_KL {p r : A → ℝ} (hp : PosLaw p) (hr : PosLaw r) (f : A → ℝ)
    {M : ℝ} (hf : ∀ i, |f i| ≤ M) :
    ((∑ i, p i * f i) - (∑ i, r i * f i))^2 ≤ M^2 * (4 * KL p r) := by
  have h : |∑ i, (p i - r i) * f i| ≤ M * ∑ i, |p i - r i| := by
    rw [mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
    rw [abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hf i) (abs_nonneg _)
  have H := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs, mul_pow] at H
  simp only [sub_mul, sum_sub_distrib] at H
  exact H.trans (mul_le_mul_of_nonneg_left (variation_KL hp hr) (sq_nonneg _))

end Indicios
end

/- Comprobación de dependencias. Conjecture es un enunciado. -/
#check Indicios.Conjecture
#print axioms Indicios.Singular.preserves
#print axioms Indicios.Singular.genuine_mixture
#print axioms Indicios.budget_eq_loss
#print axioms Indicios.budget_nonneg
#print axioms Indicios.one_piece
#print axioms Indicios.lag_KL
#print axioms Indicios.gains_in_fiber
#print axioms Indicios.oneInput
#print axioms Indicios.earlier
#print axioms Indicios.removeInteractions
#print axioms Indicios.frobenius
#print axioms Indicios.blockEstimate
#print axioms Indicios.small_union
#print axioms Indicios.successive_limits
#print axioms Indicios.fill_matching
#print axioms Indicios.split_iff
#print axioms Indicios.hc_all
#print axioms Indicios.flat_product_bound
#print axioms Indicios.smooth_small
#print axioms Indicios.variation_KL
#print axioms Indicios.observable_KL

end

section


/-! # De la pérdida original a la predicción de cada salida -/
noncomputable section
namespace Indicios
open Finset
variable {q n : ℕ}

def movieEquiv (F : Equiv.Perm (Word n q)) : Word n q × Word n q ≃ Movie n q where
  toFun p i := (F p.1 i, p.2 i)
  invFun z := (F.symm (fun i => (z i).1),fun i => (z i).2)
  left_inv := by intro p; simp
  right_inv := by intro z; funext i; simp

def future (K : Kernel q) (F : Equiv.Perm (Word n q)) (x y : Word n q) :=
  prodK K n x (F.symm y)

theorem future_pos {K : Kernel q} (h : Admissible K)
    (F : Equiv.Perm (Word n q)) (x : Word n q) : PosLaw (future K F x) := by
  have hx : PosLaw (prodK K n x) :=
    posTensor (p := fun i => K (x i)) (fun i => ⟨h.positive _, h.stochastic _⟩)
  exact ⟨fun y => hx.1 _, (F.symm.sum_comp (prodK K n x)).trans hx.2⟩

def errEnergy (K : Kernel q) (F : Equiv.Perm (Word n q)) (i : Fin n) (R : Kernel q) :=
  ∑ x, ∑ b, (marg (future K F x) i b - R (F x i) b)^2

theorem costEnergy {K : Kernel q} (h : Admissible K) (F : Equiv.Perm (Word n q)) :
    ∃ R : Fin n → Kernel q, (∑ i, errEnergy K F i (R i)) ≤
      4 * ((q:ℝ)^n * budget K F) := by
  haveI : NeZero q := ⟨h.prime.ne_zero⟩
  let p := coded K F
  let r := marg p
  let z (i : Fin n) (a : Letters q) := ∑ b, r i (a,b)
  have hr (i) : PosLaw (r i) := posMarg (coded_pos h F) i
  have hz (i) : PosLaw (z i) := by
    refine ⟨fun a => sum_pos (fun b _ => (hr i).1 _) univ_nonempty, ?_⟩
    rw [← (hr i).2, Fintype.sum_prod_type]
  let R (i : Fin n) (a b : Letters q) := r i (a,b) / z i a
  have hR (i a) : PosLaw (R i a) := by
    refine ⟨fun b => div_pos ((hr i).1 _) ((hz i).1 _), ?_⟩
    unfold R
    rw [← sum_div]
    exact div_self ((hz i).1 a).ne'
  let μ (_ : Word n q) := ((q:ℝ)^n)⁻¹
  let ν x := tensor z (F x)
  let M x := tensor (fun i => R i (F x i))
  have hq : (0:ℝ) < q := by exact_mod_cast h.prime.pos
  have hμ : PosLaw μ := by
    refine ⟨fun x => by unfold μ; positivity, ?_⟩
    simp [μ, Word, Letters, Fintype.card_fun]
  have hν : PosLaw ν :=
    ⟨fun x => (posTensor hz).1 _, (Equiv.sum_comp F (tensor z)).trans (posTensor hz).2⟩
  have hM (x) : PosLaw (M x) := posTensor (fun i => hR i _)
  have hp (w : Word n q × Word n q) :
      p (movieEquiv F w) = joinLaw μ (future K F) w := by
    have eq : (both F).symm (movieEquiv F w) = fun i => (w.1 i, F.symm w.2 i) := by
      funext i
      change (F.symm (F w.1) i, F.symm w.2 i) = _
      rw [F.symm_apply_apply]
    change joint n K ((both F).symm (movieEquiv F w)) = _
    rw [eq]
    simp [joint,tensor,pairLaw,prod_div_distrib,joinLaw,μ,future,prodK,div_eq_mul_inv,mul_comm,prod_mul_distrib]
  have hq' (w : Word n q × Word n q) :
      tensor r (movieEquiv F w) = joinLaw ν M w := by
    unfold joinLaw ν M tensor
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    exact (mul_div_cancel₀ _ ((hz i).1 (F w.1 i)).ne').symm
  have hb : budget K F = KL μ ν + ∑ x, μ x * KL (future K F x) (M x) := by
    rw [budget_eq_loss h F, ← KL_chain hμ hν (future_pos h F) hM]
    change KL p (tensor r) = _
    unfold KL
    rw [← (movieEquiv F).sum_comp]
    simp_rw [hp,hq']
  have H : (∑ x, KL (future K F x) (M x)) ≤ (q:ℝ)^n * budget K F := by
    rw [hb]
    have hh := KL_nonneg hμ hν
    simp only [μ, ← mul_sum, mul_add, ← mul_assoc, mul_inv_cancel₀
      (show (q:ℝ)^n ≠ 0 by positivity), one_mul]
    exact le_add_of_nonneg_left (mul_nonneg (by positivity) hh)
  refine ⟨R, ?_⟩
  unfold errEnergy
  rw [sum_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left H (by norm_num : (0:ℝ) ≤ 4))
  rw [mul_sum]
  refine sum_le_sum fun x _ => ?_
  have h1 := sum_marginal_le (future_pos h F x)
    (r := fun i => R i (F x i)) (fun i => hR i _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 (by norm_num : (0:ℝ) ≤ 4))
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  refine le_trans ?_ (variation_KL (posMarg (future_pos h F x) i) (hR i _))
  have h2 := sum_sq_le_sq_sum_of_nonneg (s := univ)
    (f := fun b => |marg (future K F x) i b - R i (F x i) b|) (fun b _ => abs_nonneg _)
  simpa only [sq_abs] using h2

end Indicios
end

/-! # Uniformidad, separación y comparación de los predictores -/
noncomputable section
namespace Indicios
open Finset
variable {q n : ℕ}

theorem observe_tensor (p : Fin n → Letters q → ℝ) (hp : ∀ i, ∑ a, p i a = 1)
    (i : Fin n) (u : Letters q → ℝ) :
    (∑ x, tensor p x * u (x i)) = ∑ b, p i b * u b := by
  let w (j : Fin n) b := p j b * (if j = i then u b else 1)
  have e (x : Word n q) : tensor p x * u (x i) = ∏ j, w j (x j) := by
    simp only [w, tensor, prod_mul_distrib, prod_ite_eq', mem_univ, if_true]
  simp_rw [e]
  rw [← Fintype.prod_sum w, prod_eq_single_of_mem i (mem_univ _)]
  · simp [w]
  · intro j _ h
    simp [w,h,hp]

theorem balanced (hq : (0:ℝ) < q) (F : Equiv.Perm (Word n q))
    (i : Fin n) (u : Letters q → ℝ) :
    (∑ x, u (F x i)) = (q:ℝ)^n * (q:ℝ)⁻¹ * ∑ b, u b := by
  let p (_ : Fin n) (_ : Letters q) := (q:ℝ)⁻¹
  have hp (j) : ∑ a, p j a = 1 := by simp [p,Letters,hq.ne']
  have h := observe_tensor p hp i u
  simp only [tensor, p, prod_const, card_univ, Fintype.card_fin, ← mul_sum, inv_pow] at h
  rw [Equiv.sum_comp F (fun x => u (x i)),mul_assoc, ← h, ← mul_assoc,
    mul_inv_cancel₀ (by positivity : (q:ℝ)^n ≠ 0), one_mul]

theorem half_mass (hq : (0:ℝ) < q) (F : Equiv.Perm (Word n q))
    (i : Fin n) (u : Letters q → ℝ) (hu : ∀ b, 0 ≤ u b) (s : Finset (Word n q))
    (hs : (s.card:ℝ) ≤ (q:ℝ)⁻¹/2 * (q:ℝ)^n) :
    2*(∑ x ∈ s, u (F x i)) ≤ ∑ x, u (F x i) := by
  rw [balanced hq]
  have hh := sum_le_sum (s := s) (fun x _ =>
    single_le_sum (s := univ) (f := u) (fun b _ => hu b) (mem_univ (F x i)))
  rw [sum_const, nsmul_eq_mul] at hh
  refine (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith) (sum_nonneg fun b _ => hu _)

def sepRows (K : Kernel q) (r : ℝ) : Prop :=
  ∀ a b, a ≠ b → r ≤ ∑ c, (K a c - K b c)^2

theorem separated {K : Kernel q} (hk : Admissible K) : ∃ r, 0 < r ∧ sepRows K r := by
  haveI : NeZero q := ⟨hk.prime.ne_zero⟩
  have diff (a b : Letters q) (hne : a ≠ b) : ∃ c, K a c ≠ K b c := by
    by_contra! heq
    let g (c : Letters q) : ℝ := (if c = a then 1 else 0) - (if c = b then 1 else 0)
    have hh := hk.definite g ⟨a, by simp [g,hne]⟩
    rw [sum_comm] at hh
    have h0 (j) : ∑ i, g i * K i j * g j = 0 := by
      rw [← sum_mul]
      simp [g, sub_mul, ite_mul, sum_sub_distrib, heq]
    simp [h0] at hh
  let d (p : Letters q × Letters q) :=
    if p.1 = p.2 then (1:ℝ) else ∑ c, (K p.1 c - K p.2 c)^2
  obtain ⟨p,_,hm⟩ := exists_min_image univ d univ_nonempty
  refine ⟨d p,?_,?_⟩
  · unfold d
    split
    · norm_num
    · rename_i h
      obtain ⟨c,hc⟩ := diff _ _ h
      exact sum_pos' (fun i _ => sq_nonneg _) ⟨c, mem_univ _, sq_pos_of_ne_zero (sub_ne_zero.mpr hc)⟩
  · intro a b hab
    simpa [d,hab] using hm (a,b) (mem_univ _)

theorem twice_sq (a b c : ℝ) : (a-b)^2 ≤ 2*(a-c)^2 + 2*(b-c)^2 := by
  nlinarith only [sq_nonneg (a+b-2*c)]

/-- En el conjunto excepcional podemos usar el mismo predictor que fuera.
Cada símbolo tiene al menos tanta masa correcta como incorrecta. -/
theorem contrast (hq : (0:ℝ) < q) {L : Kernel q} {r : ℝ} (hL : sepRows L r)
    (F : Equiv.Perm (Word n q)) (i : Fin n) (H : Word n q → Letters q) (R : Kernel q)
    (hs : let s := univ.filter (fun x => F x i ≠ H x)
          (s.card:ℝ) ≤ (q:ℝ)⁻¹/2 * (q:ℝ)^n) :
    r * ((univ.filter (fun x => F x i ≠ H x)).card : ℝ) ≤
      2 * ∑ x, ∑ b, (L (H x) b - R (F x i) b)^2 := by
  let P x := F x i ≠ H x
  let s := univ.filter P
  let u a := ∑ b, (L a b - R a b)^2
  let v x := ∑ b, (L (H x) b - R (F x i) b)^2
  have hh := half_mass hq F i u (fun a => sum_nonneg fun _ _ => sq_nonneg _) s hs
  have h1 : (∑ x ∈ s, u (F x i)) ≤ ∑ x ∈ univ.filter (fun x => ¬P x), v x := by
    have he : (∑ x ∈ univ.filter (fun x => ¬P x), v x) =
        ∑ x ∈ univ.filter (fun x => ¬P x), u (F x i) := by
      refine sum_congr rfl fun x hx => ?_
      have hx' : F x i = H x := not_ne_iff.mp (mem_filter.mp hx).2
      simp only [u,v,hx']
    rw [he]
    rw [← sum_filter_add_sum_filter_not univ P (fun x => u (F x i))] at hh
    unfold s at hh ⊢
    linarith
  have h2 (x) (hx : x ∈ s) : r ≤ 2 * u (F x i) + 2 * v x := by
    refine (hL _ _ (mem_filter.mp hx).2).trans ?_
    unfold u v
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun b _ => twice_sq _ _ _
  have h3 := sum_le_sum (s := s) h2
  rw [sum_const,nsmul_eq_mul,mul_comm (s.card:ℝ), sum_add_distrib, ← mul_sum, ← mul_sum] at h3
  change r * (s.card:ℝ) ≤ 2 * ∑ x, v x
  rw [← sum_filter_add_sum_filter_not univ P v]
  change r * (s.card:ℝ) ≤ 2 * ((∑ x ∈ s, v x) + _)
  linarith

end Indicios
end

/-! # La suavización se aplica a la diferencia entre indicadores -/
noncomputable section
namespace Indicios
open Finset
variable {q n : ℕ}

def renamed (K : Kernel q) (σ : Equiv.Perm (Letters q)) (a b : Letters q) :=
  K (σ.symm a) (σ.symm b)

theorem sep_rename {K : Kernel q} {r : ℝ} (hr : sepRows K r)
    (σ : Equiv.Perm (Letters q)) : sepRows (renamed K σ) r := by
  intro a b hab
  unfold renamed
  rw [σ.symm.sum_comp (fun c => (K (σ.symm a) c - K (σ.symm b) c)^2)]
  exact hr _ _ (fun he => hab (σ.symm.injective he))

def indicatorDiff (F : Equiv.Perm (Word n q)) (i j : Fin n)
    (σ : Equiv.Perm (Letters q)) (b : Letters q) (x : Word n q) : ℝ :=
  (if F x i = b then 1 else 0) - (if σ (x j) = b then 1 else 0)

theorem transported {K : Kernel q} (hk : Admissible K) (F : Equiv.Perm (Word n q))
    (i j : Fin n) (σ : Equiv.Perm (Letters q)) (b : Letters q) (x : Word n q) :
    mv (prodK K n) (indicatorDiff F i j σ b) x =
     marg (future K F x) i b - renamed K σ (σ (x j)) b := by
  have ha : marg (future K F x) i b = ∑ y, prodK K n x y * (if F y i = b then 1 else 0) := by
    unfold marg push
    rw [← Equiv.sum_comp F]
    simp [future, mul_ite]
  have hb : (∑ y, prodK K n x y * (if σ (y j) = b then 1 else 0)) =
      renamed K σ (σ (x j)) b := by
    have h := observe_tensor (fun l : Fin n => K (x l)) (fun l => hk.stochastic _)
      j (fun a => if σ a = b then 1 else 0)
    refine h.trans ?_
    simp [renamed, Equiv.apply_eq_iff_eq_symm_apply, mul_ite]
  simp only [mv, indicatorDiff, mul_sub, sum_sub_distrib, ha, hb]

theorem perRow {K : Kernel q} (hk : Admissible K) {r : ℝ} (hr : sepRows K r)
    {a : ℝ} (hqa : a ≤ (q:ℝ)⁻¹ / 2)
    (sm : ∀ (n : ℕ) (s : Finset (Word n q)) (f : Word n q → ℝ),
      (s.card : ℝ) ≤ a * (q:ℝ)^n → (∀ i ∉ s, f i = 0) → (∀ i, f i^2 ≤ 1) →
      (∑ x, (mv (prodK K n) f x)^2) ≤ r/(8*q) * s.card)
    (F : Equiv.Perm (Word n q)) (i j : Fin n) (σ : Equiv.Perm (Letters q))
    (he : rowErr F i j σ ≤ a) (R : Kernel q) :
    (q:ℝ)^n * (r/8 * rowErr F i j σ) ≤ errEnergy K F i R := by
  have hq : (0:ℝ) < q := by exact_mod_cast hk.prime.pos
  let H (x : Word n q) := σ (x j)
  let s := univ.filter (fun x => F x i ≠ H x)
  let L := renamed K σ
  let U (x : Word n q) := marg (future K F x) i
  have hs : rowErr F i j σ = (s.card:ℝ)/(q:ℝ)^n := by
    unfold rowErr miss s H
    simp only [← ite_not (F _ i = _), ← ne_eq, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  rw [hs, div_le_iff₀ (by positivity : 0 < (q:ℝ)^n)] at he
  have ht := contrast hq (sep_rename hr σ) F i H R
    (he.trans (mul_le_mul_of_nonneg_right hqa (by positivity)))
  have hg (b : Letters q) : (∑ x, (U x b - L (H x) b)^2) ≤ r/(8*q) * s.card := by
    have h := sm n s (indicatorDiff F i j σ b) he
    simp_rw [transported hk] at h
    refine h ?_ ?_
    · intro x hx
      have hy : F x i = σ (x j) := by simpa [s,H] using hx
      simp [indicatorDiff, hy]
    · intro x
      unfold indicatorDiff
      split_ifs <;> norm_num
  have h2 := sum_le_sum (s := univ) fun b _ => hg b
  rw [sum_comm, sum_const, card_univ, nsmul_eq_mul] at h2
  have h3 : (∑ x, ∑ b, (U x b - L (H x) b)^2) ≤ r/8 * s.card := by
    refine h2.trans (le_of_eq ?_)
    simp only [Letters, Fintype.card_fin]
    field_simp
    ring
  have haux (a b c : ℝ) : (a-b)^2 ≤ 2*(c-a)^2+2*(c-b)^2 := by
    nlinarith only [sq_nonneg (a+b-2*c)]
  have h4 := sum_le_sum (s := univ) fun x _ => sum_le_sum (s := univ) fun b _ =>
    haux (L (H x) b) (R (F x i) b) (U x b)
  simp only [sum_add_distrib, ← mul_sum] at h4
  rw [hs, ← mul_assoc, mul_comm ((q:ℝ)^n), mul_assoc, mul_div_cancel₀ _ (by positivity : (q:ℝ)^n ≠ 0)]
  change r * (s.card:ℝ) ≤ 2 * ∑ x, ∑ b, (L (H x) b - R (F x i) b)^2 at ht
  change _ ≤ ∑ x, ∑ b, (U x b - R (F x i) b)^2
  linarith only [h3, h4, ht]

end Indicios
end

/-! # Resultado local completo y reducción de la conjetura al caso distante -/
noncomputable section
namespace Indicios
open Finset
variable {q : ℕ}

/-- La constante y el umbral son independientes de n y F. -/
theorem near_bound {K : Kernel q} (hk : Admissible K) :
    ∃ a : ℝ, 0 < a ∧ a < 1/4 ∧ NearBound K a := by
  haveI : NeZero q := ⟨hk.prime.ne_zero⟩
  have hq : (0:ℝ) < q := by exact_mod_cast hk.prime.pos
  obtain ⟨r,hr,hsep⟩ := separated hk
  obtain ⟨u,hu,H⟩ := smooth_small hk.stochastic hk.symm hk.positive
    (r / (8*q)) (by positivity)
  let a := min u (min ((q:ℝ)⁻¹/2) (1/8))
  have h1 : a ≤ u := min_le_left _ _
  have h2 : a ≤ (q:ℝ)⁻¹ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have h3 : a ≤ 1/8 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨a, by unfold a; positivity, by linarith, r/32, by positivity, ?_⟩
  intro n _ F j σ _ e
  obtain ⟨R,hR⟩ := costEnergy hk F
  let I := univ.filter (fun i => e i ≤ a)
  have hrow (i) (hi : i ∈ I) :
      (q:ℝ)^n * (r/8 * e i) ≤ errEnergy K F i (R i) := by
    apply perRow hk hsep h2 _ F i (j i) (σ i) (mem_filter.mp hi).2
    intro m s f hs hz hf
    have hb : (s.card:ℝ) ≤ u*(q:ℝ)^m :=
      hs.trans (mul_le_mul_of_nonneg_right h1 (by positivity))
    apply H m s f _ hz hf
    simpa [Letters] using hb
  have h4 := sum_le_sum (s := I) hrow
  rw [← mul_sum, ← mul_sum] at h4
  have h5 : (∑ i ∈ I, errEnergy K F i (R i)) ≤ ∑ i, errEnergy K F i (R i) := by
    refine sum_le_sum_of_subset_of_nonneg (subset_univ I) ?_
    intro i _ _
    unfold errEnergy
    positivity
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (q:ℝ)^n)
  change (q:ℝ)^n * (r/32 * ∑ i ∈ I, e i) ≤ _
  linarith only [h4.trans (h5.trans hR)]

/-- Estabilidad local completa para todos los códigos cuyas filas admiten
una aproximación individual de error a lo sumo a. -/
theorem local_stability {K : Kernel q} (hk : Admissible K) :
    ∃ a c : ℝ, 0 < a ∧ 0 < c ∧ ∀ n : ℕ, 0 < n → ∀ F : Equiv.Perm (Word n q),
      (∀ i, ∃ j σ, rowErr F i j σ ≤ a) →
      ∃ (π : Equiv.Perm (Fin n)) (σ : Fin n → Equiv.Perm (Letters q)),
        c * errors F π σ ≤ budget K F := by
  obtain ⟨a,ha,hcut,c,hc,H⟩ := near_bound hk
  refine ⟨a,c,ha,hc,?_⟩
  intro n hn F he
  obtain ⟨j,s,hbest⟩ := best_exists F
  have hall (i) : rowErr F i (j i) (s i) ≤ a := by
    obtain ⟨k,t,h⟩ := he i
    exact (hbest i k t).trans h
  obtain ⟨π,hπ⟩ := fill_matching hk.prime.one_lt F a hcut j s
  have h := H n hn F j s hbest
  simp [hall] at hπ h
  exact ⟨π,s,(mul_le_mul_of_nonneg_left hπ hc.le).trans h⟩

theorem remaining {K : Kernel q} (hk : Admissible K) :
    Stable K ↔ ∀ a : ℝ, 0 < a → a < 1/4 → FarBound K a := by
  constructor
  · intro h a ha hc
    exact ((split_iff hk ha hc).mp h).2
  · intro h
    obtain ⟨a,ha,hc,hh⟩ := near_bound hk
    exact stable_of_two_bounds hk hc hh (h a ha hc)

theorem remaining_global :
    Conjecture ↔ ∀ {q : ℕ} (K : Kernel q), Admissible K →
       ∀ a : ℝ, 0 < a → a < 1/4 → FarBound K a := by
  exact ⟨fun h _ K hk => (remaining hk).mp (h K hk),
    fun h _ K hk => (remaining hk).mpr (h K hk)⟩

end Indicios
end
#print axioms Indicios.costEnergy
#print axioms Indicios.separated
#print axioms Indicios.contrast
#print axioms Indicios.perRow
#print axioms Indicios.near_bound
#print axioms Indicios.local_stability
#print axioms Indicios.remaining_global

end

section


/-! # A bound on all single-site changes after one product transition -/
noncomputable section
namespace Indicios
open Finset
variable {Ω I : Type*} [Fintype Ω] [Fintype I]

theorem score_bound {p : Ω → ℝ} (hp : PosLaw p) (g : I → Ω → ℝ)
    (f : Ω → ℝ) (hf : ∀ x, f x ^ 2 ≤ 1)
    (orth : ∀ i j, i ≠ j → ∑ x, p x * g i x * g j x = 0)
    {C : ℝ} (hc : 0 < C) (bd : ∀ i, ∑ x, p x * g i x * g i x ≤ C) :
    ∑ i, (∑ x, p x * g i x * f x)^2 ≤ C := by
  classical
  let a i := ∑ x, p x * g i x * f x
  let h x := ∑ i, a i * g i x
  let S := ∑ i, a i ^ 2
  have lin (u : Ω → ℝ) :
      ∑ x, p x * h x * u x = ∑ i, a i * ∑ x, p x * g i x * u x := by
    unfold h
    simp only [mul_sum,sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun x _ => by ring
  have dot : ∑ x, p x * h x * f x = S := by
    rw [lin]
    exact sum_congr rfl fun i _ => (sq (a i)).symm
  have cross (i) : ∑ x, p x * g i x * h x = a i * ∑ x, p x * g i x * g i x := by
    have eq := lin (g i)
    rw [sum_eq_single_of_mem i (mem_univ _) (fun j _ hji => by rw [orth j i hji, mul_zero])] at eq
    rw [← eq]
    exact sum_congr rfl fun x _ => by ring
  have hh : (∑ x, p x * h x * h x) ≤ C*S := by
    rw [lin]
    unfold S
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [cross]
    nlinarith only [mul_le_mul_of_nonneg_left (bd i) (sq_nonneg (a i))]
  have hhf : (∑ x, p x * f x ^ 2) ≤ 1 := by
    rw [← hp.2]
    exact sum_le_sum fun x _ => mul_le_of_le_one_right (hp.1 x).le (hf x)
  have hv (x) : 2*C*(p x * h x * f x) ≤ p x * h x * h x + C^2 * (p x * f x ^ 2) := by
    nlinarith only [mul_nonneg (hp.1 x).le (sq_nonneg (h x-C*f x))]
  have hi := sum_le_sum (s := univ) fun x _ => hv x
  rw [← mul_sum, dot, sum_add_distrib, ← mul_sum] at hi
  change S ≤ C
  apply le_of_mul_le_mul_left _ hc
  linarith only [hi,hh,mul_le_mul_of_nonneg_left hhf (sq_nonneg C)]

variable {q n : ℕ}

def score (K : Kernel q) (a b z : Letters q) := K b z / K a z - 1

theorem score_id {K : Kernel q} (hk : Admissible K) (a b z : Letters q) :
    K a z * score K a b z = K b z - K a z := by
  rw [score, mul_sub, mul_div_cancel₀ _ (hk.positive a z).ne',mul_one]

theorem orth_score {K : Kernel q} (hk : Admissible K) (x y : Word n q) (i j : Fin n)
    (hij : i ≠ j) :
    ∑ z, prodK K n x z * score K (x i) (y i) (z i) * score K (x j) (y j) (z j) = 0 := by
  let d k a := score K (x k) (y k) a
  let p k a := K (x k) a * (if k = i then d k a else 1) * (if k = j then d k a else 1)
  have he (z : Word n q) :
      prodK K n x z * score K (x i) (y i) (z i) * score K (x j) (y j) (z j) = ∏ k, p k (z k) := by
    simp only [p,d,prodK,prod_mul_distrib,prod_ite_eq',mem_univ,if_true]
  simp_rw [he]
  rw [← Fintype.prod_sum p]
  apply prod_eq_zero (mem_univ i)
  simp only [p, d, if_true, if_neg hij, mul_one, score_id hk, sum_sub_distrib,
    hk.stochastic, sub_self]

theorem score_change {K : Kernel q} (hk : Admissible K) (x y : Word n q)
    (i : Fin n) (f : Word n q → ℝ) :
    (∑ z, prodK K n x z * score K (x i) (y i) (z i) * f z) =
      mv (prodK K n) f (Function.update x i (y i)) - mv (prodK K n) f x := by
  unfold mv
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun z _ => ?_
  rw [← sub_mul]
  congr 1
  have he : (∏ k ∈ univ.erase i, K (Function.update x i (y i) k) (z k)) =
      ∏ k ∈ univ.erase i, K (x k) (z k) := by
    exact prod_congr rfl fun k h => by rw [Function.update_of_ne (mem_erase.mp h).1]
  unfold prodK
  rw [← mul_prod_erase univ _ (mem_univ i),
    ← mul_prod_erase univ (fun k => K (Function.update x i (y i) k) (z k)) (mem_univ i),
    he, Function.update_self, mul_right_comm, score_id hk, sub_mul]

theorem pointwise_influence {K : Kernel q} (hk : Admissible K) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (f : Word n q → ℝ), (∀ x, f x ^ 2 ≤ 1) →
      ∀ (x y : Word n q),
      (∑ i, (mv (prodK K n) f (Function.update x i (y i)) - mv (prodK K n) f x)^2) ≤ C := by
  haveI : NeZero q := ⟨hk.prime.ne_zero⟩
  let w (p : Letters q × Letters q) := ∑ z, K p.1 z * (score K p.1 p.2 z)^2
  obtain ⟨p,_,hm⟩ := exists_max_image univ w univ_nonempty
  refine ⟨max 1 (w p),lt_of_lt_of_le zero_lt_one (le_max_left _ _),?_⟩
  intro n f hf x y
  have hp : PosLaw (prodK K n x) :=
    posTensor (p := fun i => K (x i)) (fun i => ⟨hk.positive _, hk.stochastic _⟩)
  let g (i : Fin n) (z : Word n q) := score K (x i) (y i) (z i)
  simp_rw [← score_change hk x y]
  refine score_bound hp g f hf (orth_score hk x y)
    (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) ?_
  intro i
  simp only [mul_assoc, ← sq]
  have h := observe_tensor (fun l : Fin n => K (x l)) (fun l => hk.stochastic _)
    i (fun a => (score K (x i) (y i) a)^2)
  exact h.le.trans ((hm (x i,y i) (mem_univ _)).trans (le_max_right _ _))

end Indicios
end

/-! # Swapping arbitrary subsets of two independent inputs -/
noncomputable section
namespace Indicios
open Finset
variable {q n : ℕ}

def front (z : Movie n q) : Word n q := fun i => (z i).1
def back (z : Movie n q) : Word n q := fun i => (z i).2
def interchange (s : Finset (Fin n)) (z : Movie n q) : Movie n q :=
  fun i => if i ∈ s then (z i).swap else z i

def flipSet (s : Finset (Fin n)) : Equiv.Perm (Movie n q) where
  toFun := interchange s
  invFun := interchange s
  left_inv := by intro z; funext i; simp [interchange]; split <;> simp
  right_inv := by intro z; funext i; simp [interchange]; split <;> simp

theorem flip_single (z : Movie n q) (i : Fin n) :
    front (flipSet {i} z) = Function.update (front z) i (back z i) := by
  funext j
  by_cases h : j = i <;> simp [front,back,flipSet,interchange,h,Function.update_apply]

theorem flip_insert (z : Movie n q) (i : Fin n) (s : Finset (Fin n)) (hi : i ∉ s) :
    flipSet (insert i s) z = flipSet {i} (flipSet s z) := by
  funext j
  by_cases h : j = i <;> simp [flipSet,interchange,h,hi]

theorem front_sum (u : Word n q → ℝ) :
    ∑ z : Movie n q, u (front z) = (q:ℝ)^n * ∑ x, u x := by
  let e := Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => Letters q) (fun _ => Letters q)
  change ∑ z, u (e z).1 = _
  rw [e.sum_comp (fun p => u p.1), Fintype.sum_prod_type_right]
  simp [Letters,Fintype.card_fun]

def changed (f : Word n q → ℝ) (s : Finset (Fin n)) : Finset (Movie n q) :=
  univ.filter (fun z => f (front z) ≠ f (front (flipSet s z)))
def changes (f : Word n q → ℝ) (s : Finset (Fin n)) : ℝ := (changed f s).card

theorem changes_eq (f : Word n q → ℝ) (s : Finset (Fin n)) :
    changes f s = ∑ z : Movie n q,
      if f (front z) ≠ f (front (flipSet s z)) then (1:ℝ) else 0 := by
  rw [← sum_filter]; simp [changes,changed]

theorem changes_insert (f : Word n q → ℝ) (s : Finset (Fin n)) (i : Fin n) (hi : i ∉ s) :
    changes f (insert i s) ≤ changes f s + changes f {i} := by
  simp only [changes_eq]
  conv_rhs =>
    rhs
    rw [← Equiv.sum_comp (flipSet s)]
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro z _
  rw [flip_insert z i s hi]
  have tri (a b c : ℝ) :
      (if a ≠ c then (1:ℝ) else 0) ≤ (if a ≠ b then 1 else 0) + (if b ≠ c then 1 else 0) := by
    split_ifs <;> norm_num
    all_goals simp_all
  exact tri _ _ _

theorem changes_empty (f : Word n q → ℝ) : changes f ∅ = 0 := by
  have e (z : Movie n q) : flipSet ∅ z = z := by funext i; simp [flipSet,interchange]
  simp [changes_eq,e]

theorem product_rows {K : Kernel q} (hk : Admissible K) (x : Word n q) :
    ∑ y, prodK K n x y = 1 :=
  (posTensor (p := fun i => K (x i)) (fun _ => ⟨hk.positive _,hk.stochastic _⟩)).2

theorem parallel_smooth {K : Kernel q} (hk : Admissible K) : SmoothSmall (parallelK K K) := by
  haveI : NeZero q := ⟨hk.prime.ne_zero⟩
  apply smooth_small
  · intro x
    rw [Fintype.sum_prod_type]
    simp only [parallelK, ← mul_sum, hk.stochastic, mul_one]
  · intro x y
    exact congrArg₂ (· * ·) (hk.symm _ _) (hk.symm _ _)
  · intro x y
    exact mul_pos (hk.positive _ _) (hk.positive _ _)

theorem pair_lift {K : Kernel q} (hk : Admissible K) (f : Word n q → ℝ)
    (z : Movie n q) :
    mv (prodK (parallelK K K) n) (f ∘ front) z = mv (prodK K n) f (front z) := by
  let e := Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => Letters q) (fun _ => Letters q)
  have h (w : Movie n q) : prodK (parallelK K K) n z w * (f ∘ front) w =
      prodK K n (front z) (e w).1 * prodK K n (back z) (e w).2 * f (e w).1 := by
    unfold prodK parallelK
    rw [prod_mul_distrib]
    rfl
  unfold mv
  simp_rw [h]
  rw [e.sum_comp (fun p => prodK K n (front z) p.1 * prodK K n (back z) p.2 * f p.1),
    Fintype.sum_prod_type]
  simp only [← sum_mul, ← mul_sum, product_rows hk, mul_one]

theorem pair_invariant (K : Kernel q) (s : Finset (Fin n)) (z w : Movie n q) :
    prodK (parallelK K K) n (flipSet s z) (flipSet s w) = prodK (parallelK K K) n z w := by
  refine prod_congr rfl fun i _ => ?_
  by_cases hi : i ∈ s <;> simp [parallelK,flipSet,interchange,hi,mul_comm]

def difference (f : Word n q → ℝ) (s : Finset (Fin n)) (z : Movie n q) :=
  f (front z) - f (front (flipSet s z))

theorem lifted_difference {K : Kernel q} (hk : Admissible K) (f : Word n q → ℝ)
    (s : Finset (Fin n)) (z : Movie n q) :
    mv (prodK (parallelK K K) n) (difference f s) z =
      difference (mv (prodK K n) f) s z := by
  unfold difference
  rw [← pair_lift hk f z, ← pair_lift hk f (flipSet s z)]
  unfold mv
  simp only [mul_sub, sum_sub_distrib, Function.comp_apply]
  congr 1
  symm
  rw [← Equiv.sum_comp (flipSet s)]
  simp only [pair_invariant]

end Indicios
end

/-! # A dichotomy for all subsets at once -/
noncomputable section
namespace Indicios
open Finset
variable {q n : ℕ}

def defect (K : Kernel q) (f : Word n q → ℝ) (lam : ℝ) :=
  ∑ x, (mv (prodK K n) f x - lam * f x)^2

def flipEnergy (g : Word n q → ℝ) (s : Finset (Fin n)) :=
  ∑ z, (difference g s z)^2

structure SeparatedValues (f : Word n q → ℝ) (lam p : ℝ) : Prop where
  unit : ∀ x, f x ^ 2 ≤ 1
  diameter : ∀ x y, (f x - f y)^2 ≤ 1
  gap : ∀ x y, f x ≠ f y → p ≤ (lam*(f x-f y))^2

theorem defect_nonneg (K : Kernel q) (f : Word n q → ℝ) (lam : ℝ) : 0 ≤ defect K f lam :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem flip_bound {f : Word n q → ℝ} {lam p : ℝ} (hf : SeparatedValues f lam p)
    (K : Kernel q) (s : Finset (Fin n)) :
    p * changes f s ≤ 2 * flipEnergy (mv (prodK K n) f) s +
      8*(q:ℝ)^n * defect K f lam := by
  let g := mv (prodK K n) f
  let r x := (g x - lam * f x)^2
  have h1 (x y : Word n q) :
      p * (if f x ≠ f y then 1 else 0) ≤
        2*(g x - g y)^2 + 4*r x + 4*r y := by
    split
    · rename_i hn
      rw [mul_one]
      refine (hf.gap x y hn).trans ?_
      unfold r
      nlinarith only [sq_nonneg (2*(g x-g y)-lam*(f x-f y)),
        sq_nonneg ((g x-lam*f x)+(g y-lam*f y))]
    · rw [mul_zero]; unfold r; positivity
  have h := sum_le_sum (s := univ) fun (z : Movie n q) _ => h1 (front z) (front (flipSet s z))
  have hr : ∑ z, r (front (flipSet s z)) = ∑ z : Movie n q, r (front z) :=
    Equiv.sum_comp (flipSet s) (fun z => r (front z))
  rw [← mul_sum, ← changes_eq, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum,
    ← mul_sum, hr, front_sum] at h
  refine h.trans (le_of_eq ?_)
  change 2*flipEnergy g s + 4*((q:ℝ)^n * defect K f lam) +
    4*((q:ℝ)^n * defect K f lam) = 2*flipEnergy g s + _
  ring

theorem light_sets {K : Kernel q} (hk : Admissible K) {p : ℝ} (hp : 0 < p) :
    ∃ a : ℝ, 0 < a ∧ ∀ (n : ℕ) (f : Word n q → ℝ) (lam : ℝ),
      SeparatedValues f lam p → ∀ s, changes f s ≤ a * ((q:ℝ)^n)^2 →
      changes f s ≤ 16*(q:ℝ)^n * defect K f lam / p := by
  obtain ⟨a,ha,hs⟩ := parallel_smooth hk (p/4) (by positivity)
  refine ⟨a,ha,?_⟩
  intro n f lam hf s hcut
  have hh : flipEnergy (mv (prodK K n) f) s ≤ p/4 * changes f s := by
    have h := hs n (changed f s) (difference f s)
    simp_rw [lifted_difference hk] at h
    refine h ?_ ?_ ?_
    · change changes f s ≤ _
      simpa only [Letters, Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,mul_pow,sq] using hcut
    · intro z hz
      have he : f (front z) = f (front (flipSet s z)) := by simpa [changed] using hz
      exact sub_eq_zero.mpr he
    · exact fun z => hf.diameter _ _
  rw [le_div_iff₀ hp]
  linarith only [hh,flip_bound hf K s]

theorem total_energy {K : Kernel q} (hk : Admissible K) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (f : Word n q → ℝ), (∀ x, f x ^ 2 ≤ 1) →
    (∑ i, flipEnergy (mv (prodK K n) f) {i}) ≤ ((q:ℝ)^n)^2 * C := by
  obtain ⟨C,hc,H⟩ := pointwise_influence hk
  refine ⟨C,hc,?_⟩
  intro n f hf
  unfold flipEnergy
  rw [sum_comm]
  have h (z : Movie n q) : (∑ i, (difference (mv (prodK K n) f) {i} z)^2) ≤ C := by
    refine le_trans (le_of_eq ?_) (H n f hf (front z) (back z))
    refine sum_congr rfl fun i _ => ?_
    rw [difference, flip_single]
    ring
  have b := sum_le_sum (s := univ) (fun z _ => h z)
  simpa only [sum_const, nsmul_eq_mul,card_univ, Movie, Letters, Fintype.card_fun,
    Fintype.card_fin,Fintype.card_prod,Nat.cast_pow,Nat.cast_mul,mul_pow,sq] using b

end Indicios
end

end

section


/-! # A dimension-free selection of the coordinates to retain -/
namespace Indicios
open Finset

theorem select_sites {n : ℕ} {p a C N E : ℝ}
    (hp : 0 < p) (ha : 0 < a) (hN : 0 < N) (hE : 0 ≤ E)
    (cost : Finset (Fin n) → ℝ) (weight : Fin n → ℝ)
    (empty : cost ∅ = 0)
    (step : ∀ s i, i ∉ s → cost (insert i s) ≤ cost s + cost {i})
    (gap : ∀ s, cost s ≤ a*N^2 → cost s ≤ 16*N*E/p)
    (single : ∀ i, p * cost {i} ≤ 2 * weight i + 8*N*E)
    (hw : ∀ i, 0 ≤ weight i) (total : ∑ i, weight i ≤ N^2*C)
    (small : E < (p*a/32)*N) :
    ∃ J : Finset (Fin n), (J.card:ℝ) ≤ 4*C/(p*a) ∧ cost Jᶜ ≤ 16*N*E/p := by
  let J := univ.filter (fun i => a*N^2 < cost {i})
  have err : 2*(16*N*E/p) < a*N^2 := by
    rw [← mul_div_assoc, div_lt_iff₀ hp]
    nlinarith only [mul_lt_mul_of_pos_left small hN]
  refine ⟨J, ?_, ?_⟩
  · have lower (i) (hi : i ∈ J) : p*a*N^2 ≤ 4*weight i := by
      have hc := (mem_filter.mp hi).2
      nlinarith only [mul_lt_mul_of_pos_left hc hp, single i,
        mul_lt_mul_of_pos_left small hN, mul_pos (mul_pos hp ha) (sq_pos_of_pos hN)]
    have h1 := sum_le_sum (s := J) lower
    rw [sum_const, nsmul_eq_mul, ← mul_sum] at h1
    have h2 := sum_le_sum_of_subset_of_nonneg (f := weight) (subset_univ J)
      (fun i _ _ => hw i)
    have h := h1.trans (mul_le_mul_of_nonneg_left (h2.trans total) (by norm_num : (0:ℝ) ≤ 4))
    rw [le_div_iff₀ (mul_pos hp ha)]
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos hN)
    linarith only [h]
  · have aux (s : Finset (Fin n)) (h : ∀ i ∈ s, cost {i} ≤ a*N^2) :
        cost s ≤ 16*N*E/p := by
      induction s using Finset.induction_on with
      | empty => rw [empty]; positivity
      | @insert i s hi ih =>
        have h1 := gap _ (h i (mem_insert_self _ _))
        have h2 := ih (fun j hj => h j (mem_insert_of_mem hj))
        exact gap _ (by linarith only [step s i hi, h1, h2, err])
    apply aux
    intro i hi
    exact le_of_not_gt fun h => (mem_compl.mp hi) (mem_filter.mpr ⟨mem_univ _,h⟩)
end Indicios

/-! # Quantitative localization, with a linear bound in the squared defect -/
noncomputable section
namespace Indicios
open Finset
variable {q n : ℕ}

def supportedBy (J : Finset (Fin n)) (g : Word n q → ℝ) : Prop :=
  ∀ x y, (∀ i ∈ J, x i = y i) → g x = g y

def mismatch (f g : Word n q → ℝ) : ℝ :=
  ∑ x, if f x ≠ g x then (1:ℝ) else 0

def freeze (J : Finset (Fin n)) (x y : Word n q) : Word n q :=
  fun i => if i ∈ J then x i else y i

theorem freeze_some [NeZero q] (J : Finset (Fin n)) (f : Word n q → ℝ) :
    ∃ g : Word n q → ℝ, supportedBy J g ∧ (∀ x, ∃ y, g x = f y) ∧
      (q:ℝ)^n * mismatch f g ≤ changes f Jᶜ := by
  let g (y : Word n q) x := f (freeze J x y)
  let e := Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => Letters q) (fun _ => Letters q)
  have hf (z : Movie n q) : front (flipSet Jᶜ z) = freeze J (e z).1 (e z).2 := by
    funext i
    by_cases hi : i ∈ J <;> simp [front,flipSet,interchange,freeze,hi,e]
  have h : changes f Jᶜ = ∑ y, mismatch f (g y) := by
    rw [changes_eq]
    simp_rw [hf]
    change (∑ z, if f (e z).1 ≠ g (e z).2 (e z).1 then (1:ℝ) else 0) = _
    rw [e.sum_comp (fun w => if f w.1 ≠ g w.2 w.1 then (1:ℝ) else 0), Fintype.sum_prod_type_right]
    rfl
  obtain ⟨y,_,hy⟩ := exists_min_image univ (fun y => mismatch f (g y)) univ_nonempty
  refine ⟨g y, ?_, fun x => ⟨freeze J x y,rfl⟩, ?_⟩
  · intro u v hu
    apply congrArg f
    funext i
    by_cases h : i ∈ J
    · simp [freeze,h,hu i h]
    · simp [freeze,h]
  · rw [h]
    have hh := sum_le_sum (s := univ) hy
    simpa only [sum_const, nsmul_eq_mul,card_univ,Word,Letters,Fintype.card_fun,
      Fintype.card_fin,Nat.cast_pow] using hh

/-- The dimension-free conclusion holds for any positive separation p
between distinct scaled values. No condition is imposed on n. -/
theorem localization {K : Kernel q} (hk : Admissible K) {p : ℝ} (hp : 0 < p) :
    ∃ (D : ℕ) (δ : ℝ), 0 < δ ∧ ∀ (n : ℕ) (f : Word n q → ℝ) (lam : ℝ),
      SeparatedValues f lam p → defect K f lam < δ * (q:ℝ)^n →
      ∃ (J : Finset (Fin n)) (g : Word n q → ℝ),
        J.card ≤ D ∧ supportedBy J g ∧ (∀ x, ∃ y, g x = f y) ∧
        mismatch f g ≤ 16 * defect K f lam / p := by
  haveI : NeZero q := ⟨hk.prime.ne_zero⟩
  have hq : (0:ℝ) < q := by exact_mod_cast hk.prime.pos
  obtain ⟨a,ha,hl⟩ := light_sets hk hp
  obtain ⟨C,hc,ht⟩ := total_energy hk
  obtain ⟨D,hD⟩ := exists_nat_gt (4*C/(p*a))
  refine ⟨D,p*a/32,by positivity,?_⟩
  intro n f lam hf hd
  have hn : 0 < (q:ℝ)^n := by positivity
  obtain ⟨J,hj,hJ⟩ := select_sites hp ha hn (defect_nonneg K f lam) (changes f)
    (fun i => flipEnergy (mv (prodK K n) f) {i}) (changes_empty f) (changes_insert f)
    (hl n f lam hf) (fun i => flip_bound hf K {i})
    (fun i => sum_nonneg fun _ _ => sq_nonneg _) (ht n f hf.unit) hd
  obtain ⟨g,hg,hr,hm⟩ := freeze_some J f
  refine ⟨J,g,?_,hg,hr,?_⟩
  · exact_mod_cast hj.trans hD.le
  · apply le_of_mul_le_mul_left _ hn
    refine (hm.trans hJ).trans (le_of_eq ?_)
    ring

end Indicios
end

end

section


/-! # Restricting a product law to an arbitrary ordered list of distinct sites -/
noncomputable section
namespace Indicios
open Finset
variable {q n k : ℕ}

def pick (e : Fin k ↪ Fin n) (x : Word n q) : Word k q := fun i => x (e i)

theorem project_tensor (e : Fin k ↪ Fin n) (p : Fin n → Letters q → ℝ)
    (hp : ∀ i, ∑ a, p i a = 1) (z : Word k q) :
    (∑ x, if pick e x = z then tensor p x else (0:ℝ)) =
      tensor (fun i => p (e i)) z := by
  let w (i : Fin n) (a : Letters q) :=
    if ∀ j, e j = i → a = z j then p i a else 0
  have coord (j : Fin k) (a : Letters q) :
      w (e j) a = if a = z j then p (e j) a else 0 := by
    simp [w,e.injective.eq_iff]
  have he (x : Word n q) :
      (if pick e x = z then tensor p x else (0:ℝ)) = ∏ i, w i (x i) := by
    split
    · rename_i h
      refine prod_congr rfl fun i _ => ?_
      have hi : ∀ j, e j = i → x i = z j := by
        rintro j rfl
        exact congrFun h j
      exact (if_pos hi).symm
    · rename_i h
      obtain ⟨j,hj⟩ : ∃ j, x (e j) ≠ z j := by
        by_contra! hs
        exact h (funext hs)
      symm
      exact prod_eq_zero (mem_univ (e j)) (by rw [coord, if_neg hj])
  simp_rw [he]
  rw [← Fintype.prod_sum w]
  have hrest (i : Fin n) (_ : i ∈ univ) (hi : i ∉ univ.image e) : ∑ a, w i a = 1 := by
    have he' (a : Letters q) : ∀ j, e j = i → a = z j :=
      fun j h => (hi (mem_image.mpr ⟨j,mem_univ _,h⟩)).elim
    exact (sum_congr rfl (fun a _ => if_pos (he' a))).trans (hp i)
  rw [← prod_subset (subset_univ (univ.image e)) hrest, prod_image e.injective.injOn]
  refine prod_congr rfl fun j _ => ?_
  simp [coord]

theorem integrate_pick (e : Fin k ↪ Fin n) (p : Fin n → Letters q → ℝ)
    (hp : ∀ i, ∑ a, p i a = 1) (h : Word k q → ℝ) :
    (∑ x, tensor p x * h (pick e x)) = ∑ z, tensor (fun i => p (e i)) z * h z := by
  have eq (z) : push (tensor p) (pick e) z = tensor (fun i => p (e i)) z := by
    unfold push
    refine Eq.trans ?_ (project_tensor e p hp z)
    refine sum_congr rfl fun x _ => ?_
    by_cases hx : pick e x = z <;> simp [hx]
  rw [← push_expect]
  simp_rw [eq]

theorem move_pick {K : Kernel q} (hk : Admissible K) (e : Fin k ↪ Fin n)
    (g : Word k q → ℝ) (x : Word n q) :
    mv (prodK K n) (g ∘ pick e) x = mv (prodK K k) g (pick e x) :=
  integrate_pick e (fun i => K (x i)) (fun _ => hk.stochastic _) g

theorem uniform_pick (hq : (0:ℝ) < q) (e : Fin k ↪ Fin n) (h : Word k q → ℝ) :
    (∑ x, h (pick e x)) / (q:ℝ)^n = (∑ z, h z) / (q:ℝ)^k := by
  have hp (_ : Fin n) : ∑ _ : Letters q, (q:ℝ)⁻¹ = 1 := by simp [Letters,hq.ne']
  simpa only [tensor,prod_const,card_univ,Fintype.card_fin,inv_pow,← mul_sum,
    div_eq_mul_inv,← sum_mul,mul_comm] using integrate_pick e (fun _ _ => (q:ℝ)⁻¹) hp h

theorem defect_pick {K : Kernel q} (hk : Admissible K) (e : Fin k ↪ Fin n)
    (g : Word k q → ℝ) (lam : ℝ) :
    defect K (g ∘ pick e) lam / (q:ℝ)^n = defect K g lam / (q:ℝ)^k := by
  have hq : (0:ℝ) < q := by exact_mod_cast hk.prime.pos
  unfold defect
  simp_rw [move_pick hk, Function.comp_apply]
  exact uniform_pick hq e (fun z => (mv (prodK K k) g z - lam*g z)^2)

theorem describe_table [NeZero q] {J : Finset (Fin n)} {g : Word n q → ℝ}
    (hg : supportedBy J g) :
    ∃ (e : Fin J.card ↪ Fin n) (h : Word J.card q → ℝ),
      g = h ∘ pick e ∧ ∀ z, ∃ x, h z = g x := by
  let e : Fin J.card ↪ Fin n :=
    J.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype (· ∈ J))
  have h : Function.Surjective (pick (q := q) e) := e.injective.surjective_comp_right
  choose v hv using h
  refine ⟨e, g ∘ v, ?_, fun z => ⟨v z,rfl⟩⟩
  funext x
  apply hg
  intro i hi
  have he : e (J.equivFin ⟨i,hi⟩) = i := by
    change (J.equivFin.symm (J.equivFin ⟨i,hi⟩)).val = i
    simp
  have hx := congrFun (hv (pick e x)) (J.equivFin ⟨i,hi⟩)
  simp only [pick,he] at hx
  exact hx.symm

end Indicios
end

/-! # Stability of residuals and discreteness on bounded finite products -/
noncomputable section
namespace Indicios
open Finset
variable {q n : ℕ}

theorem contraction {K : Kernel q} (hk : Admissible K) (f g : Word n q → ℝ) :
    ∑ x, (mv (prodK K n) f x - mv (prodK K n) g x)^2 ≤ ∑ y, (f y - g y)^2 := by
  let T := prodK K n
  let h x := f x - g x
  let a x := mv T f x - mv T g x
  have hm (x) : (∑ y, T x y * h y) = a x := by
    simp only [h,a,mv,mul_sub,sum_sub_distrib]
  have hh (x) : (a x)^2 ≤ ∑ y, T x y * (h y)^2 := by
    have hb (y) : 2*(a x)*(T x y*h y) ≤ T x y*(h y)^2 + T x y*(a x)^2 := by
      have hp : 0 ≤ T x y := prod_nonneg fun i _ => (hk.positive _ _).le
      nlinarith only [mul_nonneg hp (sq_nonneg (a x - h y))]
    have hsum := sum_le_sum (s := univ) (fun y _ => hb y)
    have hr : ∑ y, T x y = 1 := product_rows hk x
    rw [← mul_sum, hm, sum_add_distrib,← sum_mul, hr] at hsum
    linarith
  refine (sum_le_sum (s := univ) (fun x _ => hh x)).trans (le_of_eq ?_)
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  have hc : ∑ x, T x y = 1 := by
    refine Eq.trans ?_ (product_rows hk y)
    exact sum_congr rfl fun x _ => prod_congr rfl fun i _ => hk.symm _ _
  rw [← sum_mul,hc,one_mul]

theorem transfer_defect {K : Kernel q} (hk : Admissible K)
    {f g : Word n q → ℝ} {p lam : ℝ} (hf : SeparatedValues f lam p)
    (hg : ∀ x, ∃ y, g x = f y) :
    defect K g lam ≤ 3*defect K f lam + 3*(1+lam^2)*mismatch f g := by
  let T := prodK K n
  have B (x) : (mv T g x - lam*g x)^2 ≤ 3*(mv T f x - lam*f x)^2 +
      3*(mv T f x - mv T g x)^2 + 3*lam^2*(f x - g x)^2 := by
    have h (a b c : ℝ) : (a-b+c)^2 ≤ 3*a^2+3*b^2+3*c^2 := by
      nlinarith only [sq_nonneg (a+b), sq_nonneg (a-c),sq_nonneg (b+c)]
    nlinarith only [h (mv T f x - lam*f x) (mv T f x - mv T g x) (lam*(f x - g x))]
  have hsum := sum_le_sum (s := univ) (fun x _ => B x)
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum] at hsum
  have hdiff : (∑ x, (f x-g x)^2) ≤ mismatch f g := by
    refine sum_le_sum fun x _ => ?_
    split
    · obtain ⟨y,hy⟩ := hg x
      rw [hy]
      exact hf.diameter _ _
    · rename_i h
      simp [not_ne_iff.mp h]
  have h1 := (contraction hk f g).trans hdiff
  unfold defect
  unfold T at hsum
  linarith only [h1,hsum,mul_le_mul_of_nonneg_left hdiff (sq_nonneg lam)]

theorem exact_of_defect {K : Kernel q} (g : Word n q → ℝ) (lam : ℝ)
    (h : defect K g lam = 0) : ∀ x, mv (prodK K n) g x = lam * g x := by
  intro x
  have hx := single_le_sum (s := univ)
    (f := fun y => (mv (prodK K n) g y - lam * g y)^2)
    (fun y _ => sq_nonneg _) (mem_univ x)
  change _ ≤ defect K g lam at hx
  rw [h] at hx
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hx (sq_nonneg _)))

theorem discrete_residual {K : Kernel q} (hk : Admissible K)
    {B : Type} [Fintype B] [Nonempty B] (v : B → ℝ) (lam : ℝ) (D : ℕ) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ k : ℕ, k ≤ D → ∀ g : Word k q → B,
      defect K (v ∘ g) lam / (q:ℝ)^k < γ → defect K (v ∘ g) lam = 0 := by
  classical
  let I := Σ k : Fin (D+1), Word k.val q → B
  let d (i : I) := defect K (v ∘ i.2) lam / (q:ℝ)^i.1.val
  let u (i : I) := if d i = 0 then (1:ℝ) else d i
  have hq : (0:ℝ) < q := by exact_mod_cast hk.prime.pos
  haveI : Nonempty I := ⟨⟨0,fun _ => Classical.arbitrary B⟩⟩
  obtain ⟨z,_,hz⟩ := exists_min_image univ u univ_nonempty
  refine ⟨u z,?_,?_⟩
  · have h : 0 ≤ d z := div_nonneg (defect_nonneg _ _ _) (by positivity)
    unfold u
    split
    · norm_num
    · rename_i hn
      exact lt_of_le_of_ne h (Ne.symm hn)
  · intro k h g hg
    let i : I := ⟨⟨k,by omega⟩,g⟩
    have hmin := hz i (mem_univ _)
    by_contra hne
    have hi : d i ≠ 0 := div_ne_zero hne (by positivity : (q:ℝ)^k ≠ 0)
    rw [show u i = d i from if_neg hi] at hmin
    exact (not_lt_of_ge hmin) hg

end Indicios
end

/-! # Rounding a finite-valued approximate eigenfunction to an exact table -/
noncomputable section
namespace Indicios
open Finset
variable {q n : ℕ}

theorem exact_localization {K : Kernel q} (hk : Admissible K)
    {B : Type} [Fintype B] [Nonempty B] (v : B → ℝ) (lam : ℝ)
    {p : ℝ} (hp : 0 < p) :
    ∃ (D : ℕ) (δ : ℝ), 0 < δ ∧ ∀ (n : ℕ) (f : Word n q → ℝ),
      (∀ x, ∃ b, f x = v b) → SeparatedValues f lam p → defect K f lam < δ * (q:ℝ)^n →
      ∃ (k : ℕ) (e : Fin k ↪ Fin n) (h : Word k q → B),
        k ≤ D ∧ (∀ x, mv (prodK K k) (v ∘ h) x = lam * v (h x)) ∧
        mismatch f ((v ∘ h) ∘ pick e) ≤ 16 * defect K f lam / p := by
  haveI : NeZero q := ⟨hk.prime.ne_zero⟩
  have hq : (0:ℝ) < q := by exact_mod_cast hk.prime.pos
  obtain ⟨D,u,hu,H⟩ := localization hk hp
  obtain ⟨γ,hg,G⟩ := discrete_residual hk v lam D
  let c := 3 + 3*(1+lam^2)*(16/p)
  have hc : 0 < c := by unfold c; positivity
  refine ⟨D,min u (γ/c),by positivity,?_⟩
  intro n f hv hf hd
  have hn : 0 < (q:ℝ)^n := by positivity
  obtain ⟨J,g,hJ,hgJ,hr,hm⟩ := H n f lam hf
    (hd.trans_le (mul_le_mul_of_nonneg_right (min_le_left _ _) hn.le))
  have hsmall : defect K g lam / (q:ℝ)^n < γ := by
    have h1 := transfer_defect hk hf hr
    have h2 : defect K g lam ≤ c * defect K f lam := by
      refine h1.trans ?_
      have h := mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 3*(1+lam^2))
      unfold c
      exact (add_le_add (le_refl _) h).trans (le_of_eq (by ring))
    rw [div_lt_iff₀ hn]
    refine h2.trans_lt ?_
    have h3 := hd.trans_le (mul_le_mul_of_nonneg_right (min_le_right _ _) hn.le)
    refine (mul_lt_mul_of_pos_left h3 hc).trans_eq ?_
    rw [← mul_assoc,mul_div_cancel₀ _ hc.ne']
  obtain ⟨e,t,ht,ht'⟩ := describe_table hgJ
  have htB (z) : ∃ b, t z = v b := by
    obtain ⟨x,hx⟩ := ht' z
    obtain ⟨y,hy⟩ := hr x
    rw [hx,hy]
    exact hv y
  choose h hh using htB
  have eq : t = v ∘ h := funext hh
  rw [ht,eq,defect_pick hk] at hsmall
  rw [ht,eq] at hm
  exact ⟨J.card,e,h,hJ,exact_of_defect _ _ (G J.card hJ h hsmall),hm⟩

/-- Fixed nonzero eigenvalue and a fixed lookup table in the half-unit ball.
The codomain B may have repeated real values under v. -/
theorem finite_value_eigenfunction {K : Kernel q} (hk : Admissible K)
    {B : Type} [Fintype B] [Nonempty B] (v : B → ℝ) (hv : ∀ b, |v b| ≤ 1/2)
    {lam : ℝ} (hl : lam ≠ 0) :
    ∃ (D : ℕ) (δ C : ℝ), 0 < δ ∧ 0 < C ∧ ∀ (n : ℕ) (F : Word n q → B),
      defect K (v ∘ F) lam < δ * (q:ℝ)^n →
      ∃ (k : ℕ) (e : Fin k ↪ Fin n) (h : Word k q → B),
        k ≤ D ∧ (∀ x, mv (prodK K k) (v ∘ h) x = lam * v (h x)) ∧
        mismatch (v ∘ F) ((v ∘ h) ∘ pick e) ≤ C * defect K (v ∘ F) lam := by
  let u (z : B × B) := if v z.1 = v z.2 then (1:ℝ) else (lam*(v z.1-v z.2))^2
  obtain ⟨z,_,hz⟩ := exists_min_image univ u univ_nonempty
  have hp : 0 < u z := by
    unfold u
    split
    · norm_num
    · rename_i hn
      exact sq_pos_of_ne_zero (mul_ne_zero hl (sub_ne_zero.mpr hn))
  obtain ⟨D,δ,hd,H⟩ := exact_localization hk v lam hp
  refine ⟨D,δ,16/u z,hd,by positivity,?_⟩
  intro n F hF
  have hs : SeparatedValues (v ∘ F) lam (u z) := by
    have hs1 {a : ℝ} (ha : |a| ≤ 1) : a^2 ≤ 1 := by
      simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg _) ha 2
    constructor
    · exact fun x => hs1 ((hv (F x)).trans (by norm_num))
    · intro x y
      apply hs1
      exact (abs_sub _ _).trans ((add_le_add (hv _) (hv _)).trans (by norm_num))
    · intro x y h
      have h' : v (F x) ≠ v (F y) := h
      simpa only [u,if_neg h',Function.comp_apply] using hz (F x,F y) (mem_univ _)
  obtain ⟨k,e,h,hk',hlam,hm⟩ := H n (v ∘ F) (fun x => ⟨F x,rfl⟩) hs hF
  exact ⟨k,e,h,hk',hlam,hm.trans (le_of_eq (by ring))⟩

end Indicios
end
#print axioms Indicios.pointwise_influence
#print axioms Indicios.changes_insert
#print axioms Indicios.light_sets
#print axioms Indicios.total_energy
#print axioms Indicios.localization
#print axioms Indicios.describe_table
#print axioms Indicios.transfer_defect
#print axioms Indicios.exact_localization
#print axioms Indicios.finite_value_eigenfunction

end

section


noncomputable section
namespace Indicios.Binary
open Finset
variable {n : ℕ} {K : Kernel 2}

abbrev Bit := Letters 2
abbrev Cube (n : ℕ) := Word n 2

def spin (b : Bit) : ℝ := if b = 0 then 1/2 else -1/2
def rho (K : Kernel 2) := 2*K 0 0 - 1

theorem twoCases (b : Bit) : b = 0 ∨ b = 1 := by
  exact (by decide : ∀ b : Fin 2, b = 0 ∨ b = 1) b

theorem entries (hk : Admissible K) :
    K 0 1 = 1 - K 0 0 ∧ K 1 0 = 1 - K 0 0 ∧ K 1 1 = K 0 0 := by
  have h0 := hk.stochastic 0
  have h1 := hk.stochastic 1
  rw [Fin.sum_univ_two] at h0 h1
  have hh := hk.symm 0 1
  exact ⟨by linarith, by linarith, by linarith⟩

theorem rho_pos (hk : Admissible K) : 0 < rho K := by
  have h := hk.definite spin ⟨0, by norm_num [spin]⟩
  obtain ⟨a,b,c⟩ := entries hk
  simp only [Fin.sum_univ_two,a,b,c] at h
  norm_num [spin] at h
  unfold rho
  linarith

theorem spin_sq (b : Bit) : (spin b)^2 = 1/4 := by
  unfold spin; split <;> norm_num

theorem spin_inj : Function.Injective spin := by
  intro a b h
  rcases twoCases a with rfl|rfl <;> rcases twoCases b with rfl|rfl <;> norm_num [spin] at *

def join (a : Bit) (x : Cube n) : Cube (n+1) := Fin.cons a x

theorem sum_split (u : Cube (n+1) → ℝ) :
    ∑ x, u x = ∑ x : Cube n, (u (join 0 x) + u (join 1 x)) := by
  let e := Fin.consEquiv (n := n) (fun _ => Bit)
  rw [← e.sum_comp u, Fintype.sum_prod_type_right]
  simp only [Fin.sum_univ_two]
  rfl

def av (f : Cube (n+1) → ℝ) (x : Cube n) := (f (join 0 x) + f (join 1 x))/2
def dif (f : Cube (n+1) → ℝ) (x : Cube n) := (f (join 0 x) - f (join 1 x))/2

theorem split_mv (hk : Admissible K) (f : Cube (n+1) → ℝ) (x : Cube n) :
    mv (prodK K (n+1)) f (join 0 x) =
      mv (prodK K n) (av f) x + rho K * mv (prodK K n) (dif f) x ∧
    mv (prodK K (n+1)) f (join 1 x) =
      mv (prodK K n) (av f) x - rho K * mv (prodK K n) (dif f) x := by
  have h (a b : Bit) (y : Cube n) :
      prodK K (n+1) (join a x) (join b y) = K a b * prodK K n x y := by
    simp [prodK, Fin.prod_univ_succ,join]
  obtain ⟨h1,h2,h3⟩ := entries hk
  unfold mv
  constructor
  · rw [sum_split,mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun y _ => ?_
    rw [h,h,h1]
    unfold av dif rho
    ring
  · rw [sum_split,mul_sum,← sum_sub_distrib]
    refine sum_congr rfl fun y _ => ?_
    rw [h,h,h2,h3]
    unfold av dif rho
    ring

def energy (f : Cube n → ℝ) := ∑ x, (f x)^2
def corr (K : Kernel 2) (f : Cube n → ℝ) := ∑ x, f x * mv (prodK K n) f x

theorem positive_corr (hk : Admissible K) (f : Cube n → ℝ) : 0 ≤ corr K f := by
  induction n with
  | zero => simp [corr,mv,prodK,mul_self_nonneg]
  | succ n ih =>
    have eq : corr K f = 2*corr K (av f) + 2*rho K*corr K (dif f) := by
      unfold corr
      rw [sum_split,mul_sum,mul_sum,← sum_add_distrib]
      refine sum_congr rfl fun x _ => ?_
      rw [(split_mv hk f x).1,(split_mv hk f x).2]
      have ha : av f x = (f (join 0 x)+f (join 1 x))/2 := rfl
      have hd : dif f x = (f (join 0 x)-f (join 1 x))/2 := rfl
      rw [ha,hd]
      ring
    rw [eq]
    exact add_nonneg (mul_nonneg (by norm_num) (ih _))
      (mul_nonneg (mul_nonneg (by norm_num) (rho_pos hk).le) (ih _))

theorem energy_bound (hk : Admissible K) (f : Cube n → ℝ) :
    energy (mv (prodK K n) f) ≤ energy f := by
  have h := contraction hk f (fun _ => 0)
  have e (x : Cube n) : mv (prodK K n) (fun _ => 0) x = 0 := by simp [mv]
  simpa only [energy,e,sub_zero] using h

theorem centered_energy (hk : Admissible K) (f : Cube n → ℝ) (h : ∑ x, f x = 0) :
    energy (mv (prodK K n) f) ≤ (rho K)^2 * energy f := by
  induction n with
  | zero =>
    simp at h
    simp [energy,mv,prodK,h]
  | succ n ih =>
    have hc : (∑ x, av f x) = 0 := by
      unfold av
      rw [← sum_div,← sum_split,h,zero_div]
    have h1 : energy f = 2*energy (av f) + 2*energy (dif f) := by
      unfold energy
      rw [sum_split,mul_sum,mul_sum,← sum_add_distrib]
      refine sum_congr rfl fun x _ => ?_
      unfold av dif
      ring
    have h2 : energy (mv (prodK K (n+1)) f) = 2*energy (mv (prodK K n) (av f)) +
        2*(rho K)^2*energy (mv (prodK K n) (dif f)) := by
      unfold energy
      rw [sum_split,mul_sum,mul_sum,← sum_add_distrib]
      refine sum_congr rfl fun x _ => ?_
      rw [(split_mv hk f x).1,(split_mv hk f x).2]
      ring
    rw [h1,h2]
    linarith only [ih (av f) hc,
      mul_le_mul_of_nonneg_left (energy_bound hk (dif f)) (sq_nonneg (rho K))]

theorem rayleigh (hk : Admissible K) (f : Cube n → ℝ) (h : ∑ x, f x = 0) :
    defect K f (rho K) ≤ 2 * rho K * (rho K * energy f - corr K f) := by
  have he : defect K f (rho K) = energy (mv (prodK K n) f) +
      (rho K)^2 * energy f - 2 * rho K * corr K f := by
    unfold defect energy corr
    rw [mul_sum,mul_sum,← sum_add_distrib,← sum_sub_distrib]
    exact sum_congr rfl fun x _ => by ring
  rw [he]
  linarith only [centered_energy hk f h]

end Indicios.Binary
end

end

section


noncomputable section
namespace Indicios.Binary
open Finset
variable {n : ℕ} {K : Kernel 2}

theorem rho_lt (hk : Admissible K) : rho K < 1 := by
  unfold rho
  linarith [(entries hk).1,hk.positive 0 1]

theorem fixed_constant (hk : Admissible K) (v : Cube n → ℝ)
    (h : ∀ x, mv (prodK K n) v x = v x) : ∀ x y, v x = v y := by
  obtain ⟨z,_,hz⟩ := exists_max_image univ v univ_nonempty
  have hh (y : Cube n) : v y = v z := by
    by_contra bad
    have hp (x) : 0 < prodK K n z x := prod_pos fun i _ => hk.positive _ _
    have hs := sum_lt_sum (s := univ) (f := fun x => prodK K n z x * v x)
      (g := fun x => prodK K n z x * v z)
      (fun x hx => mul_le_mul_of_nonneg_left (hz x hx) (hp x).le)
      ⟨y,mem_univ _,mul_lt_mul_of_pos_left (lt_of_le_of_ne (hz y (mem_univ _)) bad) (hp y)⟩
    rw [← sum_mul,product_rows hk,one_mul] at hs
    exact (h z).not_lt hs
  exact fun x y => (hh x).trans (hh y).symm

theorem bit_rigidity (hk : Admissible K) (F : Cube n → Bit)
    (h : ∀ x, mv (prodK K n) (spin ∘ F) x = rho K * spin (F x)) :
    ∃ (i : Fin n) (s : Equiv.Perm Bit), ∀ x, F x = s (x i) := by
  induction n with
  | zero =>
    let z : Cube 0 := default
    have he : mv (prodK K 0) (spin ∘ F) z = spin (F z) := by
      simp [mv,prodK,z]
      exact congrArg (fun w => spin (F w)) (Subsingleton.elim ..)
    have hh := (h z).symm.trans he
    have hn : spin (F z) ≠ 0 := by
      unfold spin
      split <;> norm_num
    have h1 : rho K = 1 := mul_right_cancel₀ hn (hh.trans (one_mul _).symm)
    exact ((rho_lt hk).ne h1).elim
  | succ n ih =>
    let f := spin ∘ F
    have h0 (x) : mv (prodK K n) (av f) x + rho K * mv (prodK K n) (dif f) x =
        rho K * f (join 0 x) := (split_mv hk f x).1.symm.trans (h _)
    have h1 (x) : mv (prodK K n) (av f) x - rho K * mv (prodK K n) (dif f) x =
        rho K * f (join 1 x) := (split_mv hk f x).2.symm.trans (h _)
    have hd (x) : mv (prodK K n) (dif f) x = dif f x := by
      apply mul_left_cancel₀ (rho_pos hk).ne'
      rw [show dif f x = (f (join 0 x)-f (join 1 x))/2 from rfl]
      linarith only [h0 x,h1 x]
    have hc := fixed_constant hk (dif f) hd
    have decomp (x : Cube (n+1)) : join (x 0) (Fin.tail x) = x := Fin.cons_self_tail x
    by_cases he : ∀ x, dif f x = 0
    · let G (x : Cube n) := F (join 0 x)
      have heq (x) : f (join 0 x) = f (join 1 x) := by
        have hq := he x
        unfold dif at hq
        linarith
      have ha : av f = spin ∘ G := by
        funext x
        change (f (join 0 x)+f (join 1 x))/2 = f (join 0 x)
        rw [heq]
        ring
      have hG (x) : mv (prodK K n) (spin ∘ G) x = rho K * spin (G x) := by
        have hh := h0 x
        rw [hd,he,mul_zero,add_zero,ha] at hh
        exact hh
      obtain ⟨i,s,hi⟩ := ih G hG
      refine ⟨i.succ,s,?_⟩
      intro x
      have hx : F x = G (Fin.tail x) := by
        have hg (b : Bit) (y : Cube n) : F (join b y) = G y := by
          rcases twoCases b with rfl|rfl
          · rfl
          · exact spin_inj (heq y).symm
        exact (congrArg F (decomp x)).symm.trans (hg (x 0) _)
      exact hx.trans (hi (Fin.tail x))
    · push_neg at he
      obtain ⟨z,hz⟩ := he
      have ha (x) : f (join 0 x)+f (join 1 x) = 0 := by
        have hn : f (join 0 x)-f (join 1 x) ≠ 0 := by
          intro h'
          have hh := hc z x
          apply hz
          rw [hh,dif,h',zero_div]
        apply (mul_eq_zero.mp _).resolve_left hn
        have hv (w) : f w ^ 2 = 1/4 := spin_sq _
        nlinarith only [hv (join 0 x),hv (join 1 x)]
      let t (a : Bit) := F (join a z)
      have hne : t 0 ≠ t 1 := by
        intro hh
        have hx : f (join 0 z) = f (join 1 z) := congrArg spin hh
        exact hz (by rw [dif,hx,sub_self,zero_div])
      have inj : Function.Injective t := by
        intro a b hh
        rcases twoCases a with rfl|rfl <;> rcases twoCases b with rfl|rfl
        · rfl
        · exact (hne hh).elim
        · exact (hne hh.symm).elim
        · rfl
      let s := Equiv.ofBijective t ((Fintype.bijective_iff_injective_and_card t).mpr ⟨inj,rfl⟩)
      have hx (a : Bit) (x : Cube n) : F (join a x) = s a := by
        apply spin_inj
        change f (join a x) = f (join a z)
        have hh := hc x z
        unfold dif at hh
        rcases twoCases a with rfl|rfl <;> linarith only [hh,ha x,ha z]
      exact ⟨0,s,fun x => (congrArg F (decomp x)).symm.trans (hx (x 0) _)⟩

end Indicios.Binary
end

noncomputable section
namespace Indicios
open Finset
variable {n q : ℕ}

theorem marginal_prod {I A : Type*} [Fintype I] [DecidableEq I] [Fintype A]
    {p : I → A → ℝ} (hp : ∀ i, PosLaw (p i)) :
    marg (tensor p) = p := by
  classical
  funext i a
  let w (j : I) (b : A) := if j = i then (if b = a then p j b else 0) else p j b
  have h (x : I → A) : (if x i = a then tensor p x else (0:ℝ)) = ∏ j, w j (x j) := by
    split
    · rename_i hx
      refine prod_congr rfl fun j _ => ?_
      by_cases he : j = i <;> simp [w,he,hx]
    · rename_i hx
      exact (prod_eq_zero (mem_univ i) (by simp [w,hx])).symm
  unfold marg push
  simp_rw [h]
  rw [← Fintype.prod_sum w, prod_eq_single_of_mem i (mem_univ _)]
  · simp [w]
  · intro j _ hj
    simp [w,hj,(hp j).2]

theorem total_information {K : Kernel q} (hk : Admissible K) :
    wholeInfo n K = ∑ _ : Fin n, KL (pairLaw K) (baseLaw q) := by
  have hm : marg (joint n K) = fun _ => pairLaw K :=
    marginal_prod (fun _ => pair_pos hk)
  have hj : PosLaw (joint n K) := posTensor (fun _ => pair_pos hk)
  unfold wholeInfo
  rw [KL_tensor hj (fun _ => base_pos hk.prime),hm]
  have h : loss (joint n K) = 0 := by
    rw [loss,hm]
    change KL (joint n K) (joint n K) = 0
    exact sum_eq_zero fun z _ => by rw [div_self (hj.1 z).ne',Real.log_one,mul_zero]
  rw [h,zero_add]

theorem pair_test (K : Kernel q) (F : Equiv.Perm (Word n q)) (i : Fin n)
    (u : Letters q × Letters q → ℝ) :
    (∑ z, marg (coded K F) i z * u z) =
      ((q:ℝ)^n)⁻¹ * ∑ x, ∑ y, prodK K n x y * u (F x i,F y i) := by
  unfold marg
  rw [push_expect,← Equiv.sum_comp (both F)]
  have h (z : Movie n q) : coded K F (both F z) = joint n K z := by
    unfold coded; rw [Equiv.symm_apply_apply]
  simp_rw [h]
  let e := movieEquiv (Equiv.refl (Word n q))
  rw [← e.sum_comp, Fintype.sum_prod_type,mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun y _ => ?_
  have he : joint n K (e (x,y)) = ((q:ℝ)^n)⁻¹ * prodK K n x y := by
    simp [joint,tensor,pairLaw,e,movieEquiv,prod_div_distrib,prodK,div_eq_mul_inv,mul_comm,
      prod_mul_distrib]
  rw [he,mul_assoc]
  rfl

/-- Convexity in the first argument, derived directly from nonnegativity of KL. -/
theorem mixture_KL {A : Type*} [Fintype A] {p r b : A → ℝ}
    (hp : PosLaw p) (hr : PosLaw r) (hb : PosLaw b) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (h : ∀ z, p z = t * r z + (1-t) * b z) : KL p b ≤ t * KL r b := by
  have he : KL p b + t * KL r p + (1-t) * KL b p = t * KL r b := by
    unfold KL
    rw [mul_sum,mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
    refine sum_congr rfl fun z _ => ?_
    rw [Real.log_div (hp.1 z).ne' (hb.1 z).ne',
      Real.log_div (hr.1 z).ne' (hp.1 z).ne', Real.log_div (hb.1 z).ne' (hp.1 z).ne',
      Real.log_div (hr.1 z).ne' (hb.1 z).ne',h z]
    ring
  linarith only [he,mul_nonneg ht (KL_nonneg hr hp),
    mul_nonneg (sub_nonneg.mpr ht') (KL_nonneg hb hp)]

end Indicios
end

noncomputable section
namespace Indicios.Binary
open Finset
variable {n : ℕ} {K : Kernel 2}

def feature (F : Equiv.Perm (Cube n)) (i : Fin n) (x : Cube n) := spin (F x i)
def strength (K : Kernel 2) (F : Equiv.Perm (Cube n)) (i : Fin n) :=
  4 * corr K (feature F i) / (2:ℝ)^n

theorem centered (F : Equiv.Perm (Cube n)) (i : Fin n) :
    ∑ x, feature F i x = 0 := by
  unfold feature
  rw [balanced (by norm_num) F i spin]
  norm_num [Fin.sum_univ_two,spin]

theorem feature_energy (F : Equiv.Perm (Cube n)) (i : Fin n) :
    energy (feature F i) = (2:ℝ)^n / 4 := by
  unfold energy feature
  simp only [spin_sq,sum_const,card_univ,nsmul_eq_mul,Cube,Word,Bit,Letters,
    Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat]
  ring

theorem strength_nonneg (hk : Admissible K) (F : Equiv.Perm (Cube n)) (i : Fin n) :
    0 ≤ strength K F i :=
  div_nonneg (mul_nonneg (by norm_num) (positive_corr hk _)) (by positivity)

theorem defect_strength (hk : Admissible K) (F : Equiv.Perm (Cube n)) (i : Fin n) :
    defect K (feature F i) (rho K) ≤ (rho K / 2) * (rho K - strength K F i) * (2:ℝ)^n := by
  have hh := rayleigh hk _ (centered F i)
  rw [feature_energy] at hh
  refine hh.trans (le_of_eq ?_)
  unfold strength
  field_simp
  ring

theorem strength_le (hk : Admissible K) (F : Equiv.Perm (Cube n)) (i : Fin n) :
    strength K F i ≤ rho K := by
  have h := (defect_nonneg _ _ _).trans (defect_strength hk F i)
  have h1 := nonneg_of_mul_nonneg_left h (by positivity : 0 < (2:ℝ)^n)
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right h1 (half_pos (rho_pos hk)))

theorem pair_spin (hk : Admissible K) (a b : Bit) :
    pairLaw K (a,b) = 1/4 + spin a * spin b * rho K := by
  obtain ⟨h1,h2,h3⟩ := entries hk
  rcases twoCases a with rfl|rfl <;> rcases twoCases b with rfl|rfl <;>
    norm_num [spin,pairLaw,rho,h1,h2,h3] <;> ring

theorem atom (a b c d : Bit) :
    (if (c,d) = (a,b) then (1:ℝ) else 0) =
    1/4 + spin a*spin c + spin b*spin d + 4*spin a*spin b*(spin c*spin d) := by
  rcases twoCases a with rfl|rfl <;> rcases twoCases b with rfl|rfl <;>
    rcases twoCases c with rfl|rfl <;> rcases twoCases d with rfl|rfl <;> norm_num [spin] <;> decide

theorem law_spin (hk : Admissible K) (F : Equiv.Perm (Cube n)) (i : Fin n) (a b : Bit) :
    marg (coded K F) i (a,b) = 1/4 + spin a * spin b * strength K F i := by
  let f := feature F i
  let T := prodK K n
  have row (x : Cube n) : ∑ y, T x y = 1 := product_rows hk _
  have col (y : Cube n) : ∑ x, T x y = 1 := by
    refine Eq.trans ?_ (row y)
    exact sum_congr rfl fun x _ => prod_congr rfl fun j _ => hk.symm _ _
  have z1 : ∑ x, ∑ y, T x y * f x = 0 := by
    simp only [← sum_mul,row,one_mul]
    exact centered _ _
  have z2 : ∑ x, ∑ y, T x y * f y = 0 := by
    rw [sum_comm]
    simp only [← sum_mul,col,one_mul]
    exact centered _ _
  have z3 : ∑ x, ∑ y, T x y * (f x * f y) = corr K f := by
    refine sum_congr rfl fun x _ => ?_
    unfold mv
    rw [mul_sum]
    exact sum_congr rfl fun y _ => by unfold T; ring
  have z0 : ∑ x, ∑ y, T x y = (2:ℝ)^n := by
    simp [row,Cube,Word,Letters,Fintype.card_fun]
  let u (z : Bit × Bit) : ℝ := if z = (a,b) then 1 else 0
  have he (x y : Cube n) : T x y * u (F x i, F y i) =
      (1/4)*T x y + spin a*(T x y * f x) + spin b*(T x y * f y) +
        (4*spin a*spin b)*(T x y * (f x * f y)) := by
    unfold u
    rw [atom]
    unfold f feature
    ring
  have ht := pair_test K F i u
  have hh : ∑ z, marg (coded K F) i z * u z = marg (coded K F) i (a,b) := by
    simp [u,mul_ite]
  rw [hh] at ht
  change _ = ((↑(2:ℕ):ℝ)^n)⁻¹ * ∑ x, ∑ y, T x y * u (F x i,F y i) at ht
  simp_rw [he,sum_add_distrib,← mul_sum,z0,z1,z2,z3] at ht
  rw [ht]
  change _ = 1/4 + spin a*spin b * (4*corr K f / (2:ℝ)^n)
  push_cast
  field_simp
  ring

end Indicios.Binary
end

end

section


noncomputable section
namespace Indicios.Binary
open Finset
variable {n : ℕ} {K : Kernel 2}

theorem information_pos (hk : Admissible K) : 0 < KL (pairLaw K) (baseLaw 2) := by
  have ha : pairLaw K (0,0) ≠ baseLaw 2 (0,0) := by
    rw [pair_spin hk]
    norm_num [spin,baseLaw]
    linarith [rho_pos hk]
  have h : 0 < ∑ z, |pairLaw K z - baseLaw 2 z| :=
    sum_pos' (fun z _ => abs_nonneg _)
      ⟨(0,0), mem_univ _, abs_pos.mpr (sub_ne_zero.mpr ha)⟩
  linarith only [sq_pos_of_pos h, variation_KL (pair_pos hk) (base_pos hk.prime)]

def penalty (K : Kernel 2) (F : Equiv.Perm (Cube n)) (i : Fin n) :=
  KL (pairLaw K) (baseLaw 2) - KL (marg (coded K F) i) (baseLaw 2)

theorem energy_penalty (hk : Admissible K) (F : Equiv.Perm (Cube n)) (i : Fin n) :
    KL (pairLaw K) (baseLaw 2) * (defect K (feature F i) (rho K) / (2:ℝ)^n)
      ≤ penalty K F i := by
  let r := rho K
  let t := strength K F i / r
  have hr : 0 < r := rho_pos hk
  have ht : 0 ≤ t := div_nonneg (strength_nonneg hk F i) hr.le
  have hu : t ≤ 1 := (div_le_iff₀ hr).mpr ((strength_le hk F i).trans (one_mul _).ge)
  have he : t*r = strength K F i := div_mul_cancel₀ _ hr.ne'
  have hmix (z : Bit × Bit) :
      marg (coded K F) i z = t * pairLaw K z + (1-t)*baseLaw 2 z := by
    rcases z with ⟨a,b⟩
    rw [law_spin hk,pair_spin hk, ← he]
    norm_num [baseLaw]
    unfold r
    ring
  have hm := mixture_KL (posMarg (coded_pos hk F) i) (pair_pos hk)
    (base_pos hk.prime) ht hu hmix
  have h1 : defect K (feature F i) (rho K) / (2:ℝ)^n ≤ 1-t := by
    rw [div_le_iff₀ (by positivity : (0:ℝ) < 2^n)]
    refine (defect_strength hk F i).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    have hs : r^2 / 2 ≤ 1 := by
      have hlt : r < 1 := rho_lt hk
      nlinarith
    change r/2 * (r-strength K F i) ≤ 1-t
    rw [← he]
    nlinarith only [mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr hu)]
  unfold penalty
  linarith only [hm,mul_le_mul_of_nonneg_left h1 (information_pos hk).le]

theorem penalty_nonneg (hk : Admissible K) (F : Equiv.Perm (Cube n)) (i : Fin n) :
    0 ≤ penalty K F i :=
  le_trans (mul_nonneg (information_pos hk).le
    (div_nonneg (defect_nonneg _ _ _) (by positivity))) (energy_penalty hk F i)

theorem sum_penalty (hk : Admissible K) (F : Equiv.Perm (Cube n)) :
    ∑ i, penalty K F i = budget K F := by
  unfold penalty budget
  rw [sum_sub_distrib, total_information hk]

end Indicios.Binary
end

noncomputable section
namespace Indicios.Binary
open Finset
variable {n : ℕ} {K : Kernel 2}

/-- Uniform single-row separation. No other output rows need be close. -/
theorem distant_row (hk : Admissible K) {a : ℝ} (ha : 0 < a) :
    ∃ b : ℝ, 0 < b ∧ ∀ (n : ℕ) (F : Equiv.Perm (Cube n)) (i : Fin n),
      (∀ j s, a < rowErr F i j s) → b ≤ penalty K F i := by
  have hs (b : Bit) : |spin b| ≤ 1/2 := by unfold spin; split <;> rw [abs_le] <;> constructor <;> norm_num
  obtain ⟨D,δ,C,hd,hc,H⟩ := finite_value_eigenfunction hk spin hs (rho_pos hk).ne'
  let u := min δ (a/C)
  have hu : 0 < u := by unfold u; positivity
  refine ⟨KL (pairLaw K) (baseLaw 2) * u, mul_pos (information_pos hk) hu,?_⟩
  intro n F i hfar
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (information_pos hk).le) (energy_penalty hk F i)
  rw [le_div_iff₀ (by positivity : (0:ℝ) < 2^n)]
  apply le_of_not_gt
  intro hdef
  have h1 := hdef.trans_le (mul_le_mul_of_nonneg_right
    (show u ≤ δ from min_le_left _ _) (by positivity))
  obtain ⟨k,e,h,_,he,hm⟩ := H n (fun x => F x i) (by simpa only [Nat.cast_ofNat] using h1)
  obtain ⟨j,s,hj⟩ := bit_rigidity hk h he
  have heq : mismatch (spin ∘ fun x => F x i) ((spin ∘ h) ∘ pick e) =
      (∑ x, miss F i (e j) s x) := by
    refine sum_congr rfl fun x _ => ?_
    simp only [Function.comp_apply,hj,pick,spin_inj.eq_iff,ne_eq,ite_not,miss]
  rw [heq] at hm
  have h2 : C * defect K (feature F i) (rho K) < a * (2:ℝ)^n := by
    have hh := hdef.trans_le (mul_le_mul_of_nonneg_right
      (show u ≤ a/C from min_le_right _ _) (by positivity))
    refine (mul_lt_mul_of_pos_left hh hc).trans_eq ?_
    rw [← mul_assoc, mul_div_cancel₀ _ hc.ne']
  have h3 := hfar (e j) s
  unfold rowErr at h3
  push_cast at h3
  rw [lt_div_iff₀ (by positivity : (0:ℝ) < 2^n)] at h3
  exact (not_lt_of_ge hm) (h2.trans h3)

/-- The remaining estimate holds in all dimensions over two symbols. -/
theorem binary_far (hk : Admissible K) {a : ℝ} (ha : 0 < a) : FarBound K a := by
  obtain ⟨b,hb,H⟩ := distant_row hk ha
  refine ⟨b,hb,?_⟩
  intro n _ F j s hbest e
  let I := univ.filter (fun i => ¬ e i ≤ a)
  have h (i : Fin n) (hi : i ∈ I) : b ≤ penalty K F i := by
    have he : a < e i := lt_of_not_ge (mem_filter.mp hi).2
    exact H n F i fun k t => he.trans_le (hbest i k t)
  have h1 := sum_le_sum (s := I) h
  rw [sum_const, nsmul_eq_mul, mul_comm] at h1
  rw [← sum_penalty hk]
  exact h1.trans (sum_le_sum_of_subset_of_nonneg (subset_univ I)
    (fun i _ _ => penalty_nonneg hk F i))

/-- Original stability statement for every admissible binary transition matrix. -/
theorem binary_stable (K : Kernel 2) (hk : Admissible K) : Stable K := by
  exact (remaining hk).mpr fun _ ha _ => binary_far hk ha

end Indicios.Binary
end

#check Indicios.Binary.binary_stable
#print axioms Indicios.Binary.rho_pos
#print axioms Indicios.Binary.positive_corr
#print axioms Indicios.Binary.rayleigh
#print axioms Indicios.Binary.bit_rigidity
#print axioms Indicios.Binary.law_spin
#print axioms Indicios.Binary.energy_penalty
#print axioms Indicios.Binary.distant_row
#print axioms Indicios.Binary.binary_far
#print axioms Indicios.Binary.binary_stable

end

section


noncomputable section
namespace Indicios
open Finset
variable {q n : ℕ} {K : Kernel q}

/-! # Iterating independent channels and then recoding the entire word -/

def composeK {A : Type} [Fintype A] (P Q : A → A → ℝ) (x z : A) :=
  ∑ y, P x y * Q y z

/-- Index zero represents one transition, as in endpoints. -/
def atLag {A : Type} [Fintype A] (P : A → A → ℝ) : ℕ → A → A → ℝ
  | 0 => P
  | t+1 => composeK (atLag P t) P

theorem iterate_pos [NeZero q] (h : ∀ a, PosLaw (K a)) (t : ℕ) (a : Letters q) :
    PosLaw (atLag K t a) := by
  induction t with
  | zero => exact h _
  | succ t ih =>
    constructor
    · exact fun b => sum_pos (fun c _ => mul_pos (ih.1 c) ((h c).1 b)) univ_nonempty
    · rw [atLag]
      unfold composeK
      rw [sum_comm]
      simp only [← mul_sum,fun c => (h c).2,mul_one,ih.2]

theorem advance_kernel {A : Type} [Fintype A] (μ : A → ℝ) (P Q : A → A → ℝ) :
    advance (joinLaw μ P) Q = joinLaw μ (composeK P Q) := by
  classical
  funext z
  rcases z with ⟨a,b⟩
  unfold advance push
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  simp only [joinLaw,Prod.mk.injEq,composeK,mul_sum]
  simp [ite_and, mul_assoc]

theorem lag_join {A : Type} [Fintype A] (μ : A → ℝ) (P : A → A → ℝ) (t : ℕ) :
    endpoints μ P t = joinLaw μ (atLag P t) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [endpoints,ih,advance_kernel,atLag]

def parallelRows (R : Fin n → Kernel q) (x y : Word n q) :=
  ∏ i, R i (x i) (y i)

def conjugateRows (R : Fin n → Kernel q) (F : Equiv.Perm (Word n q)) (x y : Word n q) :=
  parallelRows R (F.symm x) (F.symm y)

def uniformWord (n q : ℕ) (_x : Word n q) := ((q:ℝ)^n)⁻¹

theorem uniform_pos (hq : q.Prime) (n : ℕ) : PosLaw (uniformWord n q) := by
  have h : (0:ℝ) < q := by exact_mod_cast hq.pos
  refine ⟨fun _ => by unfold uniformWord; positivity, ?_⟩
  simp [uniformWord,Word,Letters,Fintype.card_fun,h.ne']

theorem parallel_pos {R : Fin n → Kernel q} (hr : ∀ i a, PosLaw (R i a)) (x) :
    PosLaw (parallelRows R x) := posTensor (p := fun i => R i (x i)) (fun i => hr i _)

theorem conjugate_pos {R : Fin n → Kernel q} (hr : ∀ i a, PosLaw (R i a))
    (F : Equiv.Perm (Word n q)) (x) : PosLaw (conjugateRows R F x) :=
  ⟨fun _ => (parallel_pos hr (F.symm x)).1 _, (F.symm.sum_comp _).trans (parallel_pos hr _).2⟩

theorem conjugate_stationary (hk : Admissible K) (F : Equiv.Perm (Word n q)) :
    invariant (uniformWord n q) (conjugateRows (fun _ => K) F) := by
  intro y
  have h (x : Word n q) : conjugateRows (fun _ => K) F x y =
      prodK K n (F.symm y) (F.symm x) := by
    unfold conjugateRows parallelRows prodK
    exact prod_congr rfl fun i _ => hk.symm _ _
  simp_rw [h,uniformWord,← mul_sum,F.symm.sum_comp,product_rows hk,mul_one]

theorem parallel_iter (R : Fin n → Kernel q) (t) :
    atLag (parallelRows R) t = parallelRows (fun i => atLag (R i) t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [atLag,ih]
    funext x z
    unfold composeK parallelRows
    simp only [atLag,composeK]
    rw [Fintype.prod_sum (fun i b => atLag (R i) t (x i) b * R i b (z i))]
    exact sum_congr rfl fun y _ => prod_mul_distrib.symm

theorem conjugate_iter (R : Fin n → Kernel q) (F : Equiv.Perm (Word n q)) (t) :
    atLag (conjugateRows R F) t = conjugateRows (fun i => atLag (R i) t) F := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [atLag,ih]
    funext x z
    unfold composeK conjugateRows
    rw [F.symm.sum_comp (fun y => parallelRows (fun i => atLag (R i) t) (F.symm x) y *
      parallelRows R y (F.symm z)), ← parallel_iter, ← parallel_iter]
    rfl

theorem join_parallel (R : Fin n → Kernel q) (w : Word n q × Word n q) :
    joinLaw (uniformWord n q) (parallelRows R) w =
      tensor (fun i => pairLaw (R i)) (movieEquiv (Equiv.refl _) w) := by
  simp [joinLaw,uniformWord,parallelRows,tensor,pairLaw,movieEquiv,prod_div_distrib,
    div_eq_mul_inv,mul_comm,prod_mul_distrib]

theorem join_conjugate (K : Kernel q) (F : Equiv.Perm (Word n q))
    (w : Word n q × Word n q) :
    joinLaw (uniformWord n q) (conjugateRows (fun _ => K) F) w =
      coded K F (movieEquiv (Equiv.refl _) w) := by
  exact join_parallel (fun _ => K) (F.symm w.1,F.symm w.2)

theorem join_divergence (K : Kernel q) (F : Equiv.Perm (Word n q)) (R : Fin n → Kernel q) :
    KL (joinLaw (uniformWord n q) (conjugateRows (fun _ => K) F))
      (joinLaw (uniformWord n q) (parallelRows R)) =
    KL (coded K F) (tensor (fun i => pairLaw (R i))) := by
  unfold KL
  simp_rw [join_conjugate,join_parallel]
  exact (movieEquiv (Equiv.refl (Word n q))).sum_comp
    (fun z => coded K F z * Real.log (coded K F z / tensor (fun i => pairLaw (R i)) z))

end Indicios
end

noncomputable section
namespace Indicios
open Finset
variable {q n : ℕ} {K : Kernel q}

/-! # The lag estimate in the original information variables -/

def projected (K : Kernel q) (F : Equiv.Perm (Word n q)) (i : Fin n) (a b : Letters q) :=
  (q:ℝ) * marg (coded K F) i (a,b)

theorem projected_law (hq : (0:ℝ) < q) (K : Kernel q) (F : Equiv.Perm (Word n q)) :
    (fun i => pairLaw (projected K F i)) = marg (coded K F) := by
  funext i z
  rw [pairLaw,projected,mul_div_cancel_left₀ _ hq.ne']

theorem projected_pos (hk : Admissible K) (F : Equiv.Perm (Word n q))
    (i : Fin n) (a : Letters q) : PosLaw (projected K F i a) := by
  have hq : (0:ℝ) < q := by exact_mod_cast hk.prime.pos
  refine ⟨fun b => mul_pos hq ((posMarg (coded_pos hk F) i).1 (a,b)),?_⟩
  let u (b : Letters q) : ℝ := if b = a then 1 else 0
  have ht := pair_test K F i (fun z => u z.1)
  have hb := balanced hq F i u
  have hu : ∑ b, u b = 1 := by simp [u]
  rw [hu, mul_one] at hb
  simp only [← sum_mul, product_rows hk, one_mul, hb] at ht
  rw [Fintype.sum_prod_type] at ht
  have hL : (∑ b, ∑ c, marg (coded K F) i (b,c) * u b) =
      ∑ c, marg (coded K F) i (a,c) := by
    simp only [← sum_mul]
    simp [u,mul_ite]
  rw [hL] at ht
  unfold projected
  rw [← mul_sum, ht]
  field_simp

theorem pair_general (hq : q.Prime) (hk : ∀ a, PosLaw (K a)) : PosLaw (pairLaw K) := by
  have h : (0:ℝ) < q := by exact_mod_cast hq.pos
  constructor
  · exact fun x => div_pos ((hk _).1 _) h
  · rw [Fintype.sum_prod_type]
    simp only [pairLaw, ← sum_div, fun i => (hk i).2, sum_const, card_univ,
      Letters, Fintype.card_fin, nsmul_eq_mul, mul_one]
    exact div_self h.ne'

theorem coded_general (hq : q.Prime) (hk : ∀ a, PosLaw (K a))
    (F : Equiv.Perm (Word n q)) : PosLaw (coded K F) := by
  have h : PosLaw (joint n K) := posTensor (fun _ => pair_general hq hk)
  exact ⟨fun z => h.1 _, ((both F).symm.sum_comp (joint n K)).trans h.2⟩

theorem general_budget (hq : q.Prime) (hk : ∀ a, PosLaw (K a))
    (F : Equiv.Perm (Word n q)) : budget K F = loss (coded K F) := by
  have h : wholeInfo n K = KL (coded K F) (tensor (fun _ => baseLaw q)) := by
    unfold wholeInfo KL coded
    symm
    exact (both F).symm.sum_comp
      (fun z => joint n K z * Real.log (joint n K z / tensor (fun _ => baseLaw q) z))
  unfold budget
  rw [h, KL_tensor (coded_general hq hk F) (fun _ => base_pos hq)]
  exact add_sub_cancel_right _ _

/-- The cost of ignoring interactions over t+1 steps pays both for
the genuine endpoint loss and for the marginal Markov approximation. -/
theorem lag_account (hk : Admissible K) (F : Equiv.Perm (Word n q)) (t : ℕ) :
    budget (atLag K t) F + (∑ i, KL (marg (coded (atLag K t) F) i)
      (pairLaw (atLag (projected K F i) t))) ≤ ((t:ℝ)+1) * budget K F := by
  haveI : NeZero q := ⟨hk.prime.ne_zero⟩
  have hq : (0:ℝ) < q := by exact_mod_cast hk.prime.pos
  have hrow (a) : PosLaw (K a) := ⟨hk.positive a, hk.stochastic a⟩
  have hh := lag_KL (uniform_pos hk.prime n)
    (conjugate_pos (R := fun _ => K) (fun _ => hrow) F)
    (parallel_pos (projected_pos hk F)) (conjugate_stationary hk F) t
  rw [lag_join,lag_join,conjugate_iter,parallel_iter,
    join_divergence,join_divergence,projected_law hq K F] at hh
  have hP := iterate_pos hrow t
  have hR (i : Fin n) := pair_general hk.prime (iterate_pos (projected_pos hk F i) t)
  rw [KL_tensor (coded_general hk.prime hP F) hR] at hh
  rw [general_budget hk.prime hP, budget_eq_loss hk]
  exact hh

theorem lag_budget (hk : Admissible K) (F : Equiv.Perm (Word n q)) (t : ℕ) :
    0 ≤ budget (atLag K t) F ∧ budget (atLag K t) F ≤ ((t:ℝ)+1)*budget K F := by
  haveI : NeZero q := ⟨hk.prime.ne_zero⟩
  have hP := iterate_pos (K := K) (fun a => ⟨hk.positive a,hk.stochastic a⟩) t
  have h := coded_general hk.prime hP F
  constructor
  · rw [general_budget hk.prime hP]
    exact loss_nonneg h
  · refine le_trans (le_add_of_nonneg_right ?_) (lag_account hk F t)
    exact sum_nonneg fun i _ => KL_nonneg (posMarg h i)
      (pair_general hk.prime (iterate_pos (projected_pos hk F i) t))

end Indicios
end
#print axioms Indicios.lag_account
#print axioms Indicios.lag_budget

end

section


noncomputable section
namespace Indicios
open Finset
variable {q n : ℕ} {K : Kernel q}

variable {A : Type} [Fintype A]

theorem mass_le_one {p : A → ℝ} (hp : PosLaw p) (x : A) : p x ≤ 1 :=
  (single_le_sum (f := p) (fun i _ => (hp.1 i).le) (mem_univ x)).trans hp.2.le

theorem near_entropy_atom {p b r : ℝ} (hp : 0 < p) (hb : 0 < b) (hr : 0 < r) (hu : r ≤ 1) :
    |r * Real.log (r / b) - p * Real.log (p / b)| ≤
    (|Real.log (p / b)| + 1 + p⁻¹) * |r-p| := by
  have h1 : |r*Real.log (r/p)| ≤ (1+p⁻¹)*|r-p| := by
    have h2 : r*Real.log (r/p) ≤ p⁻¹*|r-p| := by
      have he : r/p - 1 ≤ p⁻¹*|r-p| := by
        have eq : r/p-1 = (r-p)/p := by rw [sub_div, div_self hp.ne']
        rw [inv_mul_eq_div,eq]
        exact div_le_div_of_nonneg_right (le_abs_self _) hp.le
      have ho := (Real.log_le_sub_one_of_pos (div_pos hr hp)).trans he
      exact (mul_le_mul_of_nonneg_left ho hr.le).trans (mul_le_of_le_one_left (by positivity) hu)
    have h3 := log_mono_bound hr hp
    have hh := abs_nonneg (r-p)
    have h4 := mul_nonneg (inv_pos.mpr hp).le hh
    rw [abs_le]
    constructor <;> linarith only [neg_le_abs (r-p),h3,hh,h4,h2]
  have he : r * Real.log (r / b) - p * Real.log (p / b) =
      Real.log (p / b)*(r-p) + r*Real.log (r/p) := by
    rw [Real.log_div hp.ne' hb.ne',Real.log_div hr.ne' hb.ne',Real.log_div hr.ne' hp.ne']
    ring
  rw [he,add_assoc,add_mul]
  exact (abs_add_le _ _).trans (add_le_add (abs_mul _ _).le h1)

theorem info_lipschitz [Nonempty A] {p b : A → ℝ} (hp : PosLaw p) (hb : PosLaw b) :
    ∃ C : ℝ, 0 < C ∧ ∀ r, PosLaw r → ∀ ε : ℝ, 0 ≤ ε → (∀ z, |r z-p z| ≤ ε) →
      |KL r b - KL p b| ≤ C*ε := by
  let c z := |Real.log (p z / b z)| + 1 + (p z)⁻¹
  have h (z) : 0 < c z := by have := hp.1 z; unfold c; positivity
  refine ⟨∑ z, c z, sum_pos (fun z _ => h z) univ_nonempty, ?_⟩
  intro r hr ε _ he
  unfold KL
  rw [← sum_sub_distrib,sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun z _ => ?_)
  exact (near_entropy_atom (hp.1 z) (hb.1 z) (hr.1 z) (mass_le_one hr z)).trans
    (mul_le_mul_of_nonneg_left (he z) (h z).le)

end Indicios
end

noncomputable section
namespace Indicios
open Finset
variable {q n : ℕ} {K : Kernel q}

theorem log_shift {x y b u : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) (hy : 0 < y)
    (hb : 0 < b) (hu : 0 < u) :
    x*Real.log (x/b) - y*Real.log (y/b) ≤
      u + (|Real.log u| + |Real.log (1+u)| + |Real.log b| + 1) * |x-y| := by
  have hxu := add_pos hx hu
  have he := mul_le_mul_of_nonneg_left
    (Real.log_le_log hx (le_add_of_nonneg_right hu.le)) hx.le
  have h2 := log_mono_bound hy hxu
  rw [Real.log_div hy.ne' hxu.ne'] at h2
  have hl : |Real.log (x+u)| ≤ |Real.log u| + |Real.log (1+u)| := by
    rw [abs_le]
    have l := Real.log_le_log hu (le_add_of_nonneg_left hx.le)
    have r := Real.log_le_log hxu (add_le_add_right hx1 u)
    constructor <;> linarith [neg_le_abs (Real.log u), le_abs_self (Real.log (1+u)),
      abs_nonneg (Real.log u),abs_nonneg (Real.log (1+u))]
  have ht : |Real.log (x+u)-Real.log b+1| ≤
      |Real.log u| + |Real.log (1+u)| + |Real.log b| + 1 := by
    exact (abs_add_le _ _).trans
      (add_le_add ((abs_sub _ _).trans (add_le_add_right hl _)) (by norm_num))
  have h3 := (le_abs_self ((Real.log (x+u)-Real.log b+1)*(x-y))).trans
    ((abs_mul _ _).le.trans (mul_le_mul_of_nonneg_right ht (abs_nonneg (x-y))))
  rw [Real.log_div hx.ne' hb.ne',Real.log_div hy.ne' hb.ne']
  linarith only [he,h2,h3]

/-- A modulus that is uniform even when the entries approach zero. -/
theorem info_continuity (hq : q.Prime) {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ p r : Letters q × Letters q → ℝ, PosLaw p → PosLaw r →
      |KL p (baseLaw q) - KL r (baseLaw q)| ≤ ε + C * KL p r := by
  haveI : NeZero q := ⟨hq.ne_zero⟩
  let N : ℝ := Fintype.card (Letters q × Letters q)
  have hn : 0 < N := by unfold N; positivity
  let u := ε/(2*N)
  have hu : 0 < u := by unfold u; positivity
  let b := (1/(q:ℝ))^2
  have hb : 0 < b := (base_pos hq).1 (0,0)
  let L := |Real.log u| + |Real.log (1+u)| + |Real.log b| + 1
  have hl : 0 < L := by unfold L; positivity
  refine ⟨2*L^2/ε,by positivity,?_⟩
  intro p r hp hr
  let d := ∑ z, |p z - r z|
  have ha (z) : |p z*Real.log (p z/baseLaw q z) - r z*Real.log (r z/baseLaw q z)| ≤
      u + L*|p z - r z| := by
    rw [abs_sub_le_iff]
    refine ⟨log_shift (hp.1 z) (mass_le_one hp z) (hr.1 z) hb hu,?_⟩
    rw [abs_sub_comm (p z) (r z)]
    exact log_shift (hr.1 z) (mass_le_one hr z) (hp.1 z) hb hu
  unfold KL
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (s := univ) fun z _ => ha z).trans ?_)
  rw [sum_add_distrib, sum_const,card_univ,nsmul_eq_mul,← mul_sum]
  change N*u + L*d ≤ ε + 2*L^2/ε * KL p r
  have heq : N*u = ε/2 := by unfold u; field_simp; ring
  rw [heq, div_mul_eq_mul_div, ← sub_le_iff_le_add',le_div_iff₀ he]
  have hd : d^2 ≤ 4*KL p r := variation_KL hp hr
  calc
    _ ≤ (L^2/2) * d^2 := by
      rw [← sub_nonneg]
      convert (show 0 ≤ (ε-L*d)^2/2 by positivity) using 1
      ring
    _ ≤ (L^2/2) * (4*KL p r) := mul_le_mul_of_nonneg_left hd (by positivity)
    _ = _ := by ring

end Indicios
end

noncomputable section
namespace Indicios
open Finset
variable {q n : ℕ} {K : Kernel q}

theorem col_iter (hk : Admissible K) (t : ℕ) (b) : ∑ a, atLag K t a b = 1 := by
  have h : ∑ a, K a b = 1 :=
    (sum_congr rfl fun a _ => hk.symm a b).trans (hk.stochastic b)
  induction t generalizing b with
  | zero => exact h
  | succ t ih =>
    have hu (a) : ∑ c, atLag K t c a = 1 :=
      ih a ((sum_congr rfl fun k _ => hk.symm k a).trans (hk.stochastic a))
    simp only [atLag,composeK]
    rw [sum_comm]
    simp only [← sum_mul,hu,one_mul,h]

theorem total_lag_info (hq : q.Prime) (hk : ∀ a, PosLaw (K a)) :
    wholeInfo n K = ∑ _ : Fin n, KL (pairLaw K) (baseLaw q) := by
  have hm : marg (joint n K) = fun _ => pairLaw K := marginal_prod (fun _ => pair_general hq hk)
  have hj : PosLaw (joint n K) := posTensor (fun _ => pair_general hq hk)
  unfold wholeInfo
  rw [KL_tensor hj (fun _ => base_pos hq),hm]
  have h : loss (joint n K) = 0 := by
    rw [loss,hm]
    change KL (joint n K) (joint n K) = 0
    exact sum_eq_zero fun z _ => by rw [div_self (hj.1 z).ne',Real.log_one,mul_zero]
  rw [h,zero_add]

def pairPerm (σ : Equiv.Perm (Letters q)) : Equiv.Perm (Letters q × Letters q) :=
  Equiv.prodCongr σ σ

theorem compare_coded {P : Kernel q} (hq : q.Prime) (hP : ∀ a, PosLaw (P a))
    (hc : ∀ b, ∑ a, P a b = 1) (F : Equiv.Perm (Word n q)) (i j : Fin n)
    (σ : Equiv.Perm (Letters q)) (z : Letters q × Letters q) :
    |marg (coded P F) i (pairPerm σ z) - pairLaw P z| ≤ 2*rowErr F i j σ := by
  classical
  have hqp : (0:ℝ) < q := by exact_mod_cast hq.pos
  let f := miss F i j σ
  let T := prodK P n
  let p (w : Letters q × Letters q) : ℝ := if w = pairPerm σ z then 1 else 0
  let r (w : Letters q × Letters q) : ℝ := if w = z then 1 else 0
  have H (x y : Word n q) :
      |p (F x i,F y i) - r (x j,y j)| ≤ f x + f y := by
    have hb : (F x i,F y i) = pairPerm σ z ↔ F x i = σ z.1 ∧ F y i = σ z.2 := by cases z; simp [pairPerm]
    have hd : (x j,y j) = z ↔ x j = z.1 ∧ y j = z.2 := by cases z; simp
    simp only [f,miss,p,r,hb,hd]
    by_cases hx : F x i = σ (x j)
    · by_cases hy : F y i = σ (y j)
      · simp [hx,hy]
      · rw [if_pos hx,if_neg hy]
        split_ifs <;> norm_num
    · rw [if_neg hx]
      split_ifs <;> norm_num
  have hrow (x) : ∑ y, T x y = 1 :=
    (posTensor (p := fun i => P (x i)) (fun i => hP _)).2
  have hcol (y) : ∑ x, T x y = 1 := by
    unfold T prodK
    rw [← Fintype.prod_sum (fun i a => P a (y i))]
    simp [hc]
  have h0 : (∑ x, ∑ y, T x y * (f x + f y)) = 2*∑ x, f x := by
    simp only [mul_add,sum_add_distrib,← sum_mul,hrow,one_mul]
    rw [sum_comm (f := fun x y => T x y * f y)]
    simp only [← sum_mul,hcol,one_mul,two_mul]
  have h1 := pair_test P F i p
  have h2 := pair_test P (Equiv.refl (Word n q)) j r
  have hm : coded P (Equiv.refl (Word n q)) = joint n P := by
    funext w
    have e : (both (Equiv.refl (Word n q))).symm w = w := by funext k; rfl
    rw [coded,e]
  rw [hm,show marg (joint n P) = (fun _ => pairLaw P) from marginal_prod (fun _ => pair_general hq hP)] at h2
  have hL : ∑ a, marg (coded P F) i a * p a = marg (coded P F) i (pairPerm σ z) := by simp [p,mul_ite]
  have hR : ∑ a, pairLaw P a * r a = pairLaw P z := by simp [r,mul_ite]
  rw [hL] at h1
  rw [hR] at h2
  rw [h1,h2,← mul_sub,abs_mul,abs_of_pos (by positivity : 0 < ((q:ℝ)^n)⁻¹)]
  have hu : 2*rowErr F i j σ = ((q:ℝ)^n)⁻¹ * ∑ x, ∑ y, T x y * (f x + f y) := by
    rw [h0,rowErr]
    unfold f
    ring
  rw [hu]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => ?_)
  have hp : 0 ≤ prodK P n x y := prod_nonneg fun k _ => ((hP _).1 _).le
  rw [← mul_sub,abs_mul,abs_of_nonneg hp]
  exact mul_le_mul_of_nonneg_left (H x y) hp

end Indicios
end
#print axioms Indicios.info_continuity
#print axioms Indicios.compare_coded

end

section


noncomputable section
namespace Indicios
open Finset
variable {q n : ℕ} {K : Kernel q}

/-- Finite form of the averaging step. A remains the set of near rows. -/
theorem two_groups {I : Type} [Fintype I] (A : I → Prop) [DecidablePred A]
    (x y z e : I → ℝ) {b C D ε T B : ℝ}
    (hb : 0 < b) (hc : 0 < C) (hd : 0 < D)
    (hx : 0 ≤ ∑ i, x i) (hz : ∀ i, 0 ≤ z i)
    (ht : (∑ i, x i) + (∑ i, z i) ≤ T*B)
    (he : b*(∑ i ∈ univ.filter A, e i) ≤ B)
    (hsmall : ∀ i, |x i| ≤ C*e i)
    (hother : ∀ i, |y i - x i| ≤ ε + D*z i) :
    let M := univ.filter (fun i => ¬ A i)
    |∑ i ∈ M, y i| ≤ (M.card:ℝ)*ε + (C/b+(1+D)*T)*B := by
  let M := univ.filter (fun i => ¬ A i)
  let N := univ.filter A
  have hnear : |∑ i ∈ N, x i| ≤ C/b*B := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (s := N)
      (fun i _ => hsmall i)).trans ?_)
    rw [← mul_sum, div_mul_eq_mul_div, le_div_iff₀ hb]
    change b * ∑ i ∈ N, e i ≤ B at he
    linarith only [mul_le_mul_of_nonneg_left he hc.le]
  have hn := sum_nonneg (s := univ) fun i _ => hz i
  have hy : |(∑ i ∈ M, y i) - (∑ i ∈ M, x i)| ≤ (M.card:ℝ)*ε + D*(T*B) := by
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (s := M)
      (fun i _ => hother i)).trans ?_)
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum]
    have h := sum_le_sum_of_subset_of_nonneg (f := z) (subset_univ M) (fun i _ _ => hz i)
    exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_left (h.trans (by linarith)) hd.le)
  have split : (∑ i ∈ N, x i) + (∑ i ∈ M, x i) = ∑ i, x i :=
    sum_filter_add_sum_filter_not univ A x
  rw [abs_le] at hnear hy
  change |∑ i ∈ M, y i| ≤ (M.card:ℝ)*ε + _
  rw [abs_le]
  constructor <;> linarith only [hnear.1,hnear.2,hy.1,hy.2,split,hx,ht,hn]

end Indicios
end

noncomputable section
namespace Indicios
open Finset
variable {q n : ℕ} {K : Kernel q}

theorem near_lag_cost (hk : Admissible K) (t : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (F : Equiv.Perm (Word n q)) i j σ,
      |KL (pairLaw (atLag K t)) (baseLaw q) -
        KL (marg (coded (atLag K t) F) i) (baseLaw q)| ≤ C * rowErr F i j σ := by
  haveI : NeZero q := ⟨hk.prime.ne_zero⟩
  have h := iterate_pos (K := K) (fun a => ⟨hk.positive a,hk.stochastic a⟩) t
  obtain ⟨C,hc,H⟩ := info_lipschitz (pair_general hk.prime h) (base_pos hk.prime)
  refine ⟨C*2,by positivity,?_⟩
  intro n F i j σ
  let m := marg (coded (atLag K t) F) i
  have hm : PosLaw m := posMarg (coded_general hk.prime h F) i
  let r := m ∘ pairPerm σ
  have hr : PosLaw r := ⟨fun z => hm.1 _, (Equiv.sum_comp (pairPerm σ) m).trans hm.2⟩
  have eq : KL r (baseLaw q) = KL m (baseLaw q) :=
    Equiv.sum_comp (pairPerm σ) (fun z => m z * Real.log (m z / baseLaw q z))
  change |KL _ _ - KL m _| ≤ _
  rw [← eq, abs_sub_comm,mul_assoc]
  exact H r hr _ (mul_nonneg (by norm_num) (row_nonneg _ _ _ _))
    (compare_coded hk.prime h (col_iter hk t) F i j σ)

def lagGap (K : Kernel q) (F : Equiv.Perm (Word n q)) (t : ℕ) (i : Fin n) :=
  KL (pairLaw (atLag K t)) (baseLaw q) -
    KL (pairLaw (atLag (projected K F i) t)) (baseLaw q)

/-- Uniform, non-asymptotic version of the lag average on distant rows.
The constant can depend on the lag and the tolerance, never on n or F. -/
theorem far_lag_estimate (hk : Admissible K) {a : ℝ} (hn : NearBound K a)
    (t : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 0 < n → ∀ (F : Equiv.Perm (Word n q)) j σ,
      SelectsBest F j σ →
      let M := univ.filter (fun i => ¬ rowErr F i (j i) (σ i) ≤ a)
      |∑ i ∈ M, lagGap K F t i| ≤ (M.card:ℝ)*ε + C * budget K F := by
  haveI : NeZero q := ⟨hk.prime.ne_zero⟩
  obtain ⟨b,hb,H⟩ := hn
  obtain ⟨C,hc,Hc⟩ := near_lag_cost hk t
  obtain ⟨D,hd,Hd⟩ := info_continuity hk.prime he
  refine ⟨C/b+(1+D)*((t:ℝ)+1),by positivity,?_⟩
  intro n hn F j σ hbest
  let e i := rowErr F i (j i) (σ i)
  let p := marg (coded (atLag K t) F)
  let r i := pairLaw (atLag (projected K F i) t)
  let x i := KL (pairLaw (atLag K t)) (baseLaw q) - KL (p i) (baseLaw q)
  let z i := KL (p i) (r i)
  have hP := iterate_pos (K := K) (fun a => ⟨hk.positive a,hk.stochastic a⟩) t
  have hp (i) : PosLaw (p i) := posMarg (coded_general hk.prime hP F) i
  have hr (i) : PosLaw (r i) := pair_general hk.prime (iterate_pos (projected_pos hk F i) t)
  have hX : ∑ i, x i = budget (atLag K t) F := by
    unfold x budget
    rw [sum_sub_distrib,total_lag_info hk.prime hP]
  have ha := lag_account hk F t
  have hs := (lag_budget hk F t).1
  rw [← hX] at ha hs
  refine two_groups (fun i => e i ≤ a) x (lagGap K F t) z e hb hc hd hs
    (fun i => KL_nonneg (hp i) (hr i)) ha (H n hn F j σ hbest) (fun i => Hc n F i (j i) (σ i)) ?_
  intro i
  change |(_ - KL (r i) (baseLaw q)) - (_ - KL (p i) (baseLaw q))| ≤ _
  rw [sub_sub_sub_cancel_left]
  exact Hd (p i) (r i) (hp i) (hr i)

end Indicios
end

noncomputable section
namespace Indicios
open Finset
variable {q n : ℕ} {K : Kernel q}

/-- A counterexample to stability must survive every finite list of lags,
with the same code and the same exceptional set for that entire list. -/
theorem simultaneous_obstruction (hk : Admissible K) (bad : ¬ Stable K) :
    ∃ a : ℝ, 0 < a ∧ a < 1/4 ∧ NearBound K a ∧
    ∀ (L : Finset ℕ) (ε : ℝ), 0 < ε →
    ∃ (n : ℕ) (F : Equiv.Perm (Word n q)), ∃ j σ, 0 < n ∧ SelectsBest F j σ ∧
      let e i := rowErr F i (j i) (σ i)
      let M := univ.filter (fun i => ¬ e i ≤ a)
      0 < M.card ∧ budget K F < ε*M.card ∧
      (∑ i ∈ univ.filter (fun i => e i ≤ a), e i) < ε*M.card ∧
      ∀ t ∈ L, |∑ i ∈ M, lagGap K F t i| < ε*M.card := by
  obtain ⟨a,ha,ha',hn⟩ := near_bound hk
  have hf : ¬ FarBound K a := fun h => bad (stable_of_two_bounds hk ha' hn h)
  refine ⟨a,ha,ha',hn,?_⟩
  intro L ε he
  have hs (t : ℕ) := far_lag_estimate hk hn t (half_pos he)
  choose C hC H using hs
  obtain ⟨k,_,hk'⟩ := exists_max_image (insert 0 L) C (insert_nonempty _ _)
  obtain ⟨b,hb,hB⟩ := hn
  let d := min ε (min (b*ε) (ε/(2*C k)))
  have hc := hC k
  have hd : 0 < d := by unfold d; positivity
  have hm : d ≤ ε := min_le_left _ _
  have hb' : d ≤ b*ε := (min_le_right _ _).trans (min_le_left _ _)
  have hd' : d ≤ ε/(2*C k) := (min_le_right _ _).trans (min_le_right _ _)
  have fail : ∃ (n : ℕ) (F : Equiv.Perm (Word n q)), ∃ j σ, 0 < n ∧ SelectsBest F j σ ∧
      budget K F < d * ((univ.filter (fun i => ¬ rowErr F i (j i) (σ i) ≤ a)).card:ℝ) := by
    by_contra! h
    refine hf ⟨d,hd,?_⟩
    intro n hpos F j σ best
    simpa only [not_le] using h n F j σ hpos best
  obtain ⟨n,F,j,σ,hpos,best,hcost⟩ := fail
  refine ⟨n,F,j,σ,hpos,best,?_⟩
  intro e M
  change budget K F < d * (M.card:ℝ) at hcost
  have h0 := budget_nonneg hk F
  have hM : 0 < M.card := by
    apply Nat.pos_of_ne_zero
    intro h'
    rw [h',Nat.cast_zero,mul_zero] at hcost
    exact (not_lt_of_ge h0) hcost
  refine ⟨hM,hcost.trans_le (mul_le_mul_of_nonneg_right hm (by positivity)),?_,?_⟩
  · apply lt_of_mul_lt_mul_left _ hb.le
    rw [← mul_assoc]
    exact (hB n hpos F j σ best).trans_lt (hcost.trans_le
      (mul_le_mul_of_nonneg_right hb' (by positivity)))
  · intro t ht
    have h1 := H t n hpos F j σ best
    change |∑ i ∈ M, lagGap K F t i| ≤ (M.card:ℝ)*(ε/2)+C t * budget K F at h1
    have h2 := mul_le_mul_of_nonneg_right (hk' t (mem_insert_of_mem ht)) h0
    have h3 := mul_lt_mul_of_pos_left hcost hc
    have h4 := (le_div_iff₀ (by positivity : 0 < 2*C k)).mp hd'
    linarith only [h1,h2,h3,mul_le_mul_of_nonneg_right h4 (Nat.cast_nonneg (α := ℝ) M.card)]

end Indicios
end
#print axioms Indicios.near_lag_cost
#print axioms Indicios.far_lag_estimate
#print axioms Indicios.simultaneous_obstruction

end

section


noncomputable section
namespace Indicios.Refresh
open Finset
variable {n q : ℕ} {r : ℝ}

/-- Keep the symbol with probability r, otherwise resample uniformly. -/
def noise (q : ℕ) (r : ℝ) : Kernel q :=
  fun a b => (q:ℝ)⁻¹ + r * ((if a = b then 1 else 0) - (q:ℝ)⁻¹)

def piece (S : Finset (Fin n)) (i : Fin n) (a b : Letters q) : ℝ :=
  if i ∈ S then ((if a = b then 1 else 0) - (q:ℝ)⁻¹) else (q:ℝ)⁻¹

def band (S : Finset (Fin n)) (x y : Word n q) :=
  ∏ i, piece S i (x i) (y i)

theorem piece_symm (S : Finset (Fin n)) (i : Fin n) (a b : Letters q) :
    piece S i a b = piece S i b a := by simp [piece,eq_comm]

theorem band_symm (S : Finset (Fin n)) (x y : Word n q) :
    band S x y = band S y x :=
  prod_congr rfl fun _ _ => piece_symm _ _ _ _

theorem band_expansion (x y : Word n q) (r : ℝ) :
    prodK (noise q r) n x y = ∑ S : Finset (Fin n), r^S.card * band S x y := by
  have hu : (univ : Finset (Fin n)).powerset = univ := by ext; simp
  unfold prodK noise
  simp_rw [add_comm ((q:ℝ)⁻¹)]
  rw [prod_add,hu]
  refine sum_congr rfl fun S _ => ?_
  have h1 : univ.filter (fun i => i ∈ S) = S := by ext; simp
  have h2 : univ.filter (fun i => i ∉ S) = univ \ S := by ext; simp
  rw [prod_mul_distrib,prod_const,band]
  unfold piece
  rw [prod_ite,h1,h2,mul_assoc]

theorem resolution (x y : Word n q) :
    (∑ S : Finset (Fin n), band S x y) = if x = y then 1 else 0 := by
  have e := band_expansion x y 1
  simp only [one_pow,one_mul] at e
  rw [← e]
  have h (i : Fin n) : noise q 1 (x i) (y i) = if x i = y i then 1 else 0 := by
    unfold noise; ring
  simp only [prodK,h,prod_boole,mem_univ,true_implies]
  by_cases hxy : x = y
  · simp [hxy]
  · rw [if_neg (mt funext hxy),if_neg hxy]

theorem piece_square (hq : (0:ℝ) < q) (S : Finset (Fin n)) (i : Fin n) (a b : Letters q) :
    (∑ c, piece S i a c * piece S i c b) = piece S i a b := by
  by_cases hi : i ∈ S
  · simp only [piece,if_pos hi,sub_mul,mul_sub,sum_sub_distrib]
    simp [ite_mul,mul_ite,Letters,eq_comm,hq.ne']
  · simp [piece,hi,Letters,← mul_assoc,hq.ne']

theorem piece_eigen (hq : (0:ℝ) < q) (S : Finset (Fin n)) (i : Fin n) (a b : Letters q) :
    (∑ c, noise q r a c * piece S i c b) =
      (if i ∈ S then r else 1) * piece S i a b := by
  have hn (c : Letters q) : noise q r a c =
      (1-r)*(q:ℝ)⁻¹ + r*(if a=c then 1 else 0) := by unfold noise; ring
  by_cases hi : i ∈ S <;>
    simp only [hn,piece,hi,ite_true,ite_false,add_mul,mul_sub,sum_add_distrib,sum_sub_distrib] <;>
    simp [mul_ite,ite_mul,Letters,← mul_assoc,hq.ne'] <;> field_simp
  all_goals ring

theorem band_square (hq : (0:ℝ) < q) (S : Finset (Fin n)) (x y : Word n q) :
    (∑ z, band S x z * band S z y) = band S x y := by
  unfold band
  simp_rw [← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i a => piece S i (x i) a * piece S i a (y i))]
  simp_rw [piece_square hq]

theorem band_eigen (hq : (0:ℝ) < q) (S : Finset (Fin n)) (x y : Word n q) (r : ℝ) :
    (∑ z, prodK (noise q r) n x z * band S z y) = r^S.card * band S x y := by
  unfold band prodK
  simp_rw [← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i a => noise q r (x i) a * piece S i a (y i))]
  simp_rw [piece_eigen hq]
  have h1 : univ.filter (fun i => i ∈ S) = S := by ext; simp
  rw [prod_mul_distrib,prod_ite,h1]
  simp


theorem noise_symm (a b : Letters q) : noise q r a b = noise q r b a := by
  simp [noise,eq_comm]

theorem noise_admissible (hq : q.Prime) (hr : 0 < r) (hl : r < 1) :
    Admissible (noise q r) := by
  have hp : (0:ℝ) < q := by exact_mod_cast hq.pos
  have he (a b : Letters q) : noise q r a b =
      (1-r)*(q:ℝ)⁻¹ + r*(if a=b then 1 else 0) := by unfold noise; ring
  refine ⟨hq, noise_symm, ?_, ?_, ?_⟩
  · intro a b
    rw [he]
    exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hl) (by positivity)) (by split <;> positivity)
  · intro a
    simp [he, mul_ite, sum_add_distrib,Letters]
    field_simp
  · rintro f ⟨i,hi⟩
    have eq : (∑ a, ∑ b, f a * noise q r a b * f b) =
        (1-r)*(q:ℝ)⁻¹*(∑ a, f a)^2 + r*∑ a, (f a)^2 := by
      simp_rw [he,mul_add,add_mul,sum_add_distrib]
      congr 1
      · simp only [← mul_sum,← sum_mul]; ring
      · simp [mul_ite,ite_mul,mul_sum]
        exact sum_congr rfl fun _ _ => by ring
    rw [eq]
    exact add_pos_of_nonneg_of_pos (mul_nonneg
      (mul_nonneg (sub_nonneg.mpr hl.le) (by positivity)) (sq_nonneg _))
      (mul_pos hr (sum_pos' (fun _ _ => sq_nonneg _) ⟨i,mem_univ _,sq_pos_of_ne_zero hi⟩))

theorem lag_noise (hq : (0:ℝ) < q) (r : ℝ) (t : ℕ) :
    atLag (noise q r) t = noise q (r^(t+1)) := by
  induction t with
  | zero => simp [atLag]
  | succ t ih =>
    rw [atLag,ih]
    funext a b
    unfold composeK
    have h (u : ℝ) (a b : Letters q) : noise q u a b =
      (1-u)*(q:ℝ)⁻¹ + u*(if a=b then 1 else 0) := by unfold noise; ring
    simp only [h,add_mul,mul_add,sum_add_distrib]
    simp [mul_ite,ite_mul,Letters,pow_succ]
    split <;> field_simp <;> ring

end Indicios.Refresh
end
#print axioms Indicios.Refresh.band_eigen
#print axioms Indicios.Refresh.noise_admissible
#print axioms Indicios.Refresh.lag_noise

end

section


noncomputable section
namespace Indicios.Refresh
open Finset
variable {n q : ℕ} {r : ℝ}

theorem pull_mv {A : Type} [Fintype A] {P Q : A → A → ℝ} (f : A → ℝ)
    (hp : ∀ x y, P x y = P y x) {c : ℝ}
    (he : ∀ x y, (∑ z, P x z * Q z y) = c * Q x y) (x : A) :
    (∑ z, P z x * mv Q f z) = c * mv Q f x := by
  simp only [mv,mul_sum,← mul_assoc]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  simp_rw [fun z => hp z x]
  rw [← sum_mul,he]

theorem dual_mv {A : Type} [Fintype A] {P Q : A → A → ℝ} (f : A → ℝ)
    (hp : ∀ x y, P x y = P y x) {c : ℝ}
    (he : ∀ x y, (∑ z, P x z * Q z y) = c * Q x y) :
    (∑ z, mv P f z * mv Q f z) = c * ∑ x, f x * mv Q f x := by
  conv_lhs => arg 2; ext z; lhs; unfold mv
  simp only [sum_mul,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_left_comm,← pull_mv f hp he x,mul_sum]
  exact sum_congr rfl fun z _ => by ring

theorem expand_right (f g : Word n q → ℝ) (r : ℝ) :
    (∑ z, g z * mv (prodK (noise q r) n) f z) =
    ∑ S : Finset (Fin n), r^S.card * ∑ z, g z * mv (band S) f z := by
  simp only [mv,band_expansion,sum_mul,mul_sum]
  rw [sum_comm (f := fun S z => ∑ y, r^S.card * (g z * (band S z y * f y)))]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem centered_gap (hq : (0:ℝ) < q) (hr : 0 < r) (hl : r < 1)
    {f : Word n q → ℝ} (hf : ∑ x, f x = 0) :
    defect (noise q r) f r ≤
      r * ∑ x, f x * (r * f x - mv (prodK (noise q r) n) f x) := by
  let T := prodK (noise q r) n
  have hT (x y : Word n q) : T x y = T y x :=
    prod_congr rfl fun _ _ => noise_symm _ _
  have h : (∑ x, mv T f x * mv T f x) ≤ r * ∑ x, f x * mv T f x := by
    rw [expand_right f (mv T f) r, expand_right f f r, mul_sum]
    refine sum_le_sum fun S _ => ?_
    rw [dual_mv f hT (fun x y => band_eigen hq S x y r)]
    by_cases he : S = ∅
    · subst S
      have hc (x) : mv (band ∅) f x = 0 := by
        simp [mv,band,piece,← mul_sum,hf]
      simp [hc]
    · have hp : r^S.card ≤ r := pow_le_of_le_one hr.le hl.le (card_pos.mpr (nonempty_iff_ne_empty.mpr he)).ne'
      have hn : 0 ≤ ∑ x, f x * mv (band S) f x := by
        have e := dual_mv (Q := band S) f (band_symm S)
          (c := 1) (fun x y => by rw [one_mul,band_square hq])
        rw [one_mul] at e
        rw [← e]
        exact sum_nonneg fun x _ => mul_self_nonneg _
      rw [mul_left_comm r]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hp hn) (by positivity)
  rw [defect,mul_sum]
  have h' := sub_nonpos.mpr h
  rw [mul_sum,← sum_sub_distrib] at h'
  apply sub_nonpos.mp
  rw [← sum_sub_distrib]
  refine le_trans (le_of_eq ?_) h'
  exact sum_congr rfl fun _ _ => by unfold T; ring
end Indicios.Refresh
end

noncomputable section
namespace Indicios.Refresh
open Finset
variable {n q : ℕ} {r : ℝ}

theorem only_singletons (hq : (0:ℝ) < q) (hr : 0 < r) (hl : r < 1)
    {f : Word n q → ℝ} (hf : ∀ x, mv (prodK (noise q r) n) f x = r * f x)
    (S : Finset (Fin n)) (hs : S.card ≠ 1) (x : Word n q) :
    mv (band S) f x = 0 := by
  let T := prodK (noise q r) n
  have hT (u v : Word n q) : T u v = T v u :=
    prod_congr rfl fun _ _ => noise_symm _ _
  have hh : r * mv (band S) f x = r^S.card * mv (band S) f x := by
    rw [← pull_mv f hT (fun u v => band_eigen hq S u v r) x]
    have he : (∑ z, T z x * mv (band S) f z) = ∑ y, band S x y * mv T f y := by
      simp only [mv,mul_sum,← mul_assoc]
      rw [sum_comm]
      conv_rhs => rw [sum_comm]
      refine sum_congr rfl fun y _ => ?_
      rw [← sum_mul,← sum_mul]
      simp_rw [fun z => hT z x]
      rw [band_eigen hq]
      simp_rw [fun z => band_symm S x z,fun z => hT z y,mul_comm (band S _ x)]
      rw [band_eigen hq,band_symm S y x]
    rw [he]
    simp only [T,hf]
    simp only [mv,mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  have ne : r ≠ r^S.card := by
    by_cases h0 : S.card = 0
    · rw [h0,pow_zero]; exact hl.ne
    · obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show 2 ≤ S.card by omega)
      rw [hk,pow_add]
      exact (lt_of_le_of_lt (mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ hr.le hl.le))
        (by nlinarith : r^2 < r)).ne'
  exact (mul_eq_zero.mp (by rw [sub_mul,hh,sub_self] :
    (r-r^S.card)*mv (band S) f x = 0)).resolve_left (sub_ne_zero.mpr ne)

theorem singleton_additive (hq : (0:ℝ) < q) (hr : 0 < r) (hl : r < 1)
    {f : Word n q → ℝ} (hf : ∀ x, mv (prodK (noise q r) n) f x = r * f x) :
    ∃ h : Fin n → Letters q → ℝ, ∀ x, f x = ∑ i, h i (x i) := by
  refine ⟨fun i b => mv (band {i}) f (fun _ => b),fun x => ?_⟩
  have hr' : (∑ S : Finset (Fin n), mv (band S) f x) = f x := by
    unfold mv
    rw [sum_comm]
    simp [← sum_mul,resolution]
  rw [← hr']
  let w : Fin n → Finset (Fin n) := fun i => {i}
  have hw : Function.Injective w := by intro i j; simp [w]
  have hs (S : Finset (Fin n)) (_ : S ∈ univ) (hn : S ∉ univ.image w) :
      mv (band S) f x = 0 := by
    apply only_singletons hq hr hl hf
    intro h
    obtain ⟨j,rfl⟩ := card_eq_one.mp h
    exact hn (mem_image.mpr ⟨j,mem_univ _,rfl⟩)
  rw [← sum_subset (subset_univ (univ.image w)) hs,sum_image hw.injOn]
  refine sum_congr rfl fun i _ => ?_
  refine sum_congr rfl fun y _ => ?_
  congr 1
  exact prod_congr rfl fun j _ => by by_cases e : j = i <;> simp [w,piece,e]

end Indicios.Refresh
end

noncomputable section
namespace Indicios.Refresh
open Finset
variable {n q : ℕ} {r : ℝ}

variable {k : ℕ}

def freq (g : Word k q → Letters q) (b : Letters q) : ℝ :=
  (∑ z, if g z = b then (1:ℝ) else 0) / (q:ℝ)^k

theorem discrete_freq [NeZero q] (D : ℕ) :
    ∃ d : ℝ, 0 < d ∧ ∀ k : ℕ, k ≤ D → ∀ (g : Word k q → Letters q) b,
      |freq g b - (q:ℝ)⁻¹| < d → freq g b = (q:ℝ)⁻¹ := by
  classical
  let I := Σ k : Fin (D+1), (Word k.val q → Letters q) × Letters q
  let u (i : I) := |freq i.2.1 i.2.2 - (q:ℝ)⁻¹|
  let w (i : I) := if u i = 0 then (1:ℝ) else u i
  haveI : Nonempty I := ⟨⟨0,fun _ => 0,0⟩⟩
  obtain ⟨i,_,hi⟩ := exists_min_image univ w univ_nonempty
  refine ⟨w i,?_,?_⟩
  · unfold w
    split
    · norm_num
    · rename_i h
      exact lt_of_le_of_ne (abs_nonneg _) (Ne.symm h)
  · intro k hk g b hb
    let j : I := ⟨⟨k,by omega⟩,g,b⟩
    by_contra he
    have hj : u j ≠ 0 := abs_ne_zero.mpr (sub_ne_zero.mpr he)
    have h := hi j (mem_univ _)
    rw [show w j = u j from if_neg hj] at h
    exact (not_lt_of_ge h) hb

theorem compare_freq (hq : (0:ℝ) < q) (F : Equiv.Perm (Word n q)) (i : Fin n)
    (e : Fin k ↪ Fin n) (g : Word k q → Letters q) {v : Letters q → ℝ}
    (hv : Function.Injective v) (b : Letters q) :
    |freq g b - (q:ℝ)⁻¹| ≤ mismatch (fun x => v (F x i)) ((v ∘ g) ∘ pick e) / (q:ℝ)^n := by
  let w : Letters q → ℝ := fun a => if a = b then 1 else 0
  have hh : (∑ x, w (F x i)) / (q:ℝ)^n = (q:ℝ)⁻¹ := by
    rw [balanced hq]
    simp [w,mul_comm _ ((q:ℝ)⁻¹),hq.ne']
  have hg : (∑ x, w (g (pick e x))) / (q:ℝ)^n = freq g b := uniform_pick hq e (w ∘ g)
  rw [← hg,← hh,← sub_div,abs_div,abs_of_pos (by positivity : 0 < (q:ℝ)^n),
    ← sum_sub_distrib]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
  simp only [Function.comp_apply,ne_eq,hv.eq_iff,w]
  by_cases hx : F x i = g (pick e x)
  · simp [hx]
  · rw [if_pos hx]
    split <;> split <;> norm_num

theorem symbol_law (hq : (0:ℝ) < q) (g : Word k q → Letters q)
    (hg : ∀ b, freq g b = (q:ℝ)⁻¹) {v : Letters q → ℝ} (hv : Function.Injective v) :
    SingleLaw (v ∘ g) := by
  refine ⟨v,fun b => ?_⟩
  by_cases h : ∃ a, v a = b
  · obtain ⟨a,rfl⟩ := h
    simp only [Function.comp_apply,hv.eq_iff,Fintype.card_fin]
    rw [sum_ite_eq' _ a, if_pos (mem_univ _),mul_one]
    have ha := hg a
    rw [freq,div_eq_iff (by positivity)] at ha
    have h' : (q:ℝ) * (∑ z, if g z = a then (1:ℝ) else 0) = (q:ℝ)^k := by
      rw [ha,← mul_assoc,mul_inv_cancel₀ hq.ne',one_mul]
    exact_mod_cast h'
  · push_neg at h
    simp [h]

end Indicios.Refresh
end
#print axioms Indicios.Refresh.centered_gap
#print axioms Indicios.Refresh.singleton_additive
#print axioms Indicios.Refresh.compare_freq
#print axioms Indicios.Refresh.symbol_law

end

section


noncomputable section
namespace Indicios.Refresh
open Finset
variable {n q : ℕ} {r : ℝ}

theorem coordinate_of_law (hq : q.Prime) {k : ℕ} (g : Word k q → Letters q)
    (hg : ∀ b, freq g b = (q:ℝ)⁻¹) {v : Letters q → ℝ} (hv : Function.Injective v)
    (h : Fin k → Letters q → ℝ) (ha : ∀ x, v (g x) = ∑ i, h i (x i)) :
    ∃ (j : Fin k) (σ : Equiv.Perm (Letters q)), ∀ x, g x = σ (x j) := by
  classical
  haveI : NeZero q := ⟨hq.ne_zero⟩
  have hp : (0:ℝ) < q := by exact_mod_cast hq.pos
  have sur : Function.Surjective g := by
    intro b
    by_contra! he
    have hh := hg b
    simp [freq,he,hp.ne'] at hh
    exact hp.ne hh
  have law := symbol_law hp g hg hv
  rw [show v ∘ g = fun z => ∑ i, h i (z i) from funext ha] at law
  have ex : ∃ i, ∃ a b, h i a ≠ h i b := by
    apply Classical.byContradiction
    intro hn
    push_neg at hn
    obtain ⟨x,hx⟩ := sur (finRotate q 0)
    obtain ⟨y,hy⟩ := sur 0
    apply noFixed hq.one_lt 0
    rw [← hx]
    exact (hv (by rw [ha,ha]; exact sum_congr rfl fun i _ => hn i _ _ : v (g x) = v (g y))).trans hy
  obtain ⟨j,hj⟩ := ex
  let σ (a : Letters q) := g (fun _ => a)
  have eq (x : Word k q) : g x = σ (x j) := by
    apply hv
    unfold σ
    rw [ha,ha]
    refine sum_congr rfl fun i _ => ?_
    apply Classical.byContradiction
    intro hne
    have hji := oneInput hq h law j i hj ⟨_,_,hne⟩
    subst i
    exact hne rfl
  have onto : Function.Surjective σ := by
    intro b
    obtain ⟨x,rfl⟩ := sur b
    exact ⟨x j,(eq x).symm⟩
  exact ⟨j, Equiv.ofBijective σ ⟨Finite.injective_iff_surjective.mpr onto,onto⟩,eq⟩

theorem labels (hq : (0:ℝ) < q) :
    ∃ v : Letters q → ℝ, Function.Injective v ∧ (∀ b, |v b| ≤ 1/2) ∧ (∑ b, v b) = 0 := by
  let u (b : Letters q) : ℝ := (b.val:ℝ)/(2*q)
  let m := (∑ b, u b) / q
  have hu (b : Letters q) : 0 ≤ u b ∧ u b ≤ 1/2 := by
    constructor
    · unfold u; positivity
    · rw [show u b = _ from rfl,div_le_iff₀ (by positivity : 0 < 2*(q:ℝ))]
      have h : (b.val:ℝ) < q := by exact_mod_cast b.isLt
      linarith
  have hm : 0 ≤ m ∧ m ≤ 1/2 := by
    refine ⟨div_nonneg (sum_nonneg fun b _ => (hu b).1) hq.le,?_⟩
    rw [div_le_iff₀ hq]
    refine le_trans (sum_le_sum (fun b _ => (hu b).2)) ?_
    simp [Letters,mul_comm]
  refine ⟨fun b => u b - m,?_,?_,?_⟩
  · intro a b hab
    have h : u a = u b := sub_left_injective hab
    unfold u at h
    have e := (div_left_inj' (by positivity : 2*(q:ℝ) ≠ 0)).mp h
    exact Fin.ext (by exact_mod_cast e)
  · intro b
    rw [abs_le]
    constructor <;> linarith [(hu b).1,(hu b).2,hm.1,hm.2]
  · simp [sum_sub_distrib,Letters,m,hq.ne',mul_div_cancel₀]


/-- A uniform stability threshold for one balanced, injectively labelled symbol. -/
theorem recover_symbol (hq : q.Prime) (hr : 0 < r) (hl : r < 1)
    {v : Letters q → ℝ} (hv : Function.Injective v) (hb : ∀ b, |v b| ≤ 1/2)
    {a : ℝ} (ha : 0 < a) :
    ∃ d : ℝ, 0 < d ∧ ∀ (n : ℕ) (F : Equiv.Perm (Word n q)) i,
      defect (noise q r) (fun x => v (F x i)) r < d * (q:ℝ)^n →
      ∃ j σ, rowErr F i j σ ≤ a := by
  haveI : NeZero q := ⟨hq.ne_zero⟩
  have hp : (0:ℝ) < q := by exact_mod_cast hq.pos
  obtain ⟨D,u,C,hu,hc,H⟩ := finite_value_eigenfunction (noise_admissible hq hr hl) v hb hr.ne'
  obtain ⟨b,hb',G⟩ := discrete_freq (q:=q) D
  refine ⟨min u (min a b / C), by positivity,?_⟩
  intro n F i hd
  let f := fun x => v (F x i)
  have hn : 0 < (q:ℝ)^n := by positivity
  obtain ⟨k,e,g,hk,he,hm⟩ := H n (fun x => F x i)
    (hd.trans_le (mul_le_mul_of_nonneg_right (min_le_left _ _) hn.le))
  have hsmall : mismatch f ((v ∘ g) ∘ pick e) / (q:ℝ)^n < min a b := by
    rw [div_lt_iff₀ hn]
    refine hm.trans_lt ((mul_lt_mul_of_pos_left (hd.trans_le
      (mul_le_mul_of_nonneg_right (min_le_right _ _) hn.le)) hc).trans_eq ?_)
    rw [← mul_assoc,mul_div_cancel₀ _ hc.ne']
  have hg : ∀ z, freq g z = (q:ℝ)⁻¹ := fun z => G k hk g z
    ((compare_freq hp F i e g hv z).trans_lt (hsmall.trans_le (min_le_right _ _)))
  obtain ⟨h,hh⟩ := singleton_additive hp hr hl (f:=v ∘ g) he
  obtain ⟨j,σ,hj⟩ := coordinate_of_law hq g hg hv h hh
  refine ⟨e j,σ,le_trans (le_of_eq ?_) (hsmall.le.trans (min_le_left _ _))⟩
  unfold rowErr mismatch
  congr 1
  refine sum_congr rfl fun x _ => ?_
  simp only [miss,f,Function.comp_apply,ne_eq,hv.eq_iff,hj,pick]
  split <;> simp_all only [not_true_eq_false,not_false_eq_true,if_true,if_false]

end Indicios.Refresh
end

noncomputable section
namespace Indicios.Refresh
open Finset
variable {n q : ℕ} {r : ℝ}

def delta (a b : Letters q) : ℝ := if a=b then 1 else 0

def residual (r : ℝ) (F : Equiv.Perm (Word n q)) (i : Fin n) (x : Word n q) (b : Letters q) :=
  noise q r (F x i) b - ∑ y, prodK (noise q r) n x y * delta (F y i) b

def massGap (r : ℝ) (F : Equiv.Perm (Word n q)) (i : Fin n)
    (z : Letters q × Letters q) :=
  pairLaw (noise q r) z - marg (coded (noise q r) F) i z

def traceGap (r : ℝ) (F : Equiv.Perm (Word n q)) (i : Fin n) :=
  ∑ b, massGap r F i (b,b)

theorem test_residual (hq : (0:ℝ) < q) (r : ℝ) (F : Equiv.Perm (Word n q))
    (i : Fin n) (a b : Letters q) :
    (∑ x, delta (F x i) a * residual r F i x b) = (q:ℝ)^n * massGap r F i (a,b) := by
  have hn : 0 < (q:ℝ)^n := by positivity
  have hb := balanced hq F i (fun c => delta c a * noise q r c b)
  have h1 : (∑ c, delta c a * noise q r c b) = noise q r a b := by simp [delta,ite_mul]
  rw [h1] at hb
  have ht := pair_test (noise q r) F i (fun z => delta z.1 a * delta z.2 b)
  rw [Fintype.sum_prod_type] at ht
  have h2 : (∑ c, ∑ d, marg (coded (noise q r) F) i (c,d) * (delta c a * delta d b)) =
      marg (coded (noise q r) F) i (a,b) := by simp [delta,ite_mul,mul_ite]
  rw [h2] at ht
  simp only [residual,mul_sub,sum_sub_distrib,hb,massGap,pairLaw,ht]
  rw [mul_inv_cancel_left₀ hn.ne']
  congr 1
  · ring
  · simp only [mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem residual_energy (hq : q.Prime) (hr : 0 < r) (hl : r < 1)
    (F : Equiv.Perm (Word n q)) (i : Fin n) :
    (∑ x, ∑ b, (residual r F i x b)^2) ≤ r * ((q:ℝ)^n * traceGap r F i) := by
  have hp : (0:ℝ) < q := by exact_mod_cast hq.pos
  have hk := noise_admissible hq hr hl
  let f (b : Letters q) (x : Word n q) := delta (F x i) b - (q:ℝ)⁻¹
  let T := prodK (noise q r) n
  have gap (b : Letters q) : (∑ x, (residual r F i x b)^2) ≤
      r * ∑ x, f b x * residual r F i x b := by
    have hf : ∑ x, f b x = 0 := by
      unfold f
      rw [sum_sub_distrib,balanced hp F i (fun a => delta a b)]
      simp [delta,Letters,Word,Fintype.card_fun]
    have he (x : Word n q) : r * f b x - mv T (f b) x = residual r F i x b := by
      unfold mv f T residual
      simp only [mul_sub,sum_sub_distrib,← sum_mul,product_rows hk]
      unfold noise delta
      ring
    have h := centered_gap hp hr hl hf
    unfold defect at h
    have he' (x) : mv T (f b) x - r * f b x = -residual r F i x b := by rw [← he,neg_sub]
    simp only [show prodK (noise q r) n = T from rfl,he',neg_sq,he] at h
    exact h
  have zero (x) : ∑ b, residual r F i x b = 0 := by
    unfold residual
    rw [sum_sub_distrib,hk.stochastic,sum_comm]
    simp [← mul_sum,delta,product_rows hk]
  rw [sum_comm]
  refine (sum_le_sum (fun b _ => gap b)).trans (le_of_eq ?_)
  rw [← mul_sum,traceGap]
  congr 1
  rw [mul_sum]
  simp_rw [← test_residual hp]
  rw [sum_comm,sum_comm (f:= fun b x => delta (F x i) b * residual r F i x b)]
  refine sum_congr rfl fun x _ => ?_
  simp [f,sub_mul,sum_sub_distrib,← mul_sum,zero]

end Indicios.Refresh
end
#print axioms Indicios.Refresh.recover_symbol
#print axioms Indicios.Refresh.residual_energy

end

section


noncomputable section
namespace Indicios.Refresh
open Finset
variable {n q : ℕ} {r : ℝ}

theorem frob_trace (hq : q.Prime) (hr : 0 < r) (hl : r < 1)
    (F : Equiv.Perm (Word n q)) (i : Fin n) :
    (q:ℝ) * (∑ z, (massGap r F i z)^2) ≤ r * traceGap r F i := by
  have hp : (0:ℝ) < q := by exact_mod_cast hq.pos
  let N := (q:ℝ)^n
  have hn : 0 < N := by unfold N; positivity
  let w (a : Letters q) (x : Word n q) := delta (F x i) a
  let u := residual r F i
  have step (a b : Letters q) :
      N * ((q:ℝ) * massGap r F i (a,b)^2) ≤ ∑ x, w a x * (u x b)^2 := by
    have hc := sum_mul_sq_le_sq_mul_sq univ (w a) (fun x => w a x * u x b)
    have h1 (x) : w a x * (w a x * u x b) = w a x * u x b := by
      unfold w delta; split <;> simp
    have h2 (x) : (w a x * u x b)^2 = w a x * (u x b)^2 := by
      unfold w delta; split <;> simp
    have h3 : (∑ x, (w a x)^2) = N * (q:ℝ)⁻¹ := by
      have h := balanced hp F i (fun c => (delta c a)^2)
      simpa [w,N,delta,ite_pow] using h
    simp only [h1,h2,h3] at hc
    rw [show (∑ x, w a x * u x b) = N * massGap r F i (a,b) from
      test_residual hp r F i a b] at hc
    apply le_of_mul_le_mul_left _ (show 0 < N * (q:ℝ)⁻¹ by positivity)
    refine le_trans (le_of_eq ?_) hc
    field_simp
    ring
  apply le_of_mul_le_mul_left _ hn
  rw [Fintype.sum_prod_type,mul_sum,mul_sum]
  have h := sum_le_sum (s:=univ) fun a _ => sum_le_sum (s:=univ) fun b _ => step a b
  simp only [mul_sum]
  refine h.trans ?_
  rw [mul_left_comm N]
  refine le_trans (le_of_eq ?_) (residual_energy hq hr hl F i)
  rw [sum_comm]
  conv_lhs => arg 2; ext b; rw [sum_comm]
  simp [w,delta,ite_mul,u]
  exact sum_comm

theorem label_defect (hq : q.Prime) (hr : 0 < r) (hl : r < 1)
    (F : Equiv.Perm (Word n q)) (i : Fin n) {v : Letters q → ℝ}
    (hv : ∑ b, v b = 0) :
    defect (noise q r) (fun x => v (F x i)) r ≤
      (∑ b, v b ^ 2) * (r * ((q:ℝ)^n * traceGap r F i)) := by
  have h (x : Word n q) :
      (∑ b, v b * residual r F i x b) =
      r * v (F x i) - mv (prodK (noise q r) n) (fun y => v (F y i)) x := by
    have ht : (∑ b, v b * noise q r (F x i) b) = r * v (F x i) := by
      simp only [noise,mul_add,mul_sub,sum_add_distrib,sum_sub_distrib,
        mul_left_comm (v _) r,← sum_mul,hv,← mul_sum]
      simp [mul_ite]
    simp only [residual,mul_sub,sum_sub_distrib,ht]
    congr 1
    simp only [mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun y _ => by simp [delta,mul_ite,mv,mul_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (residual_energy hq hr hl F i)
    (sum_nonneg fun _ _ => sq_nonneg _))
  rw [mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [← neg_sub,neg_sq,← h]
  exact sum_mul_sq_le_sq_mul_sq _ v _

end Indicios.Refresh
end
#print axioms Indicios.Refresh.frob_trace
#print axioms Indicios.Refresh.label_defect

end

section


noncomputable section
namespace Indicios.Refresh
open Finset
variable {n q : ℕ} {r : ℝ}

def lo (q : ℕ) (r : ℝ) := (1-r)/(q:ℝ)^2
def hi (q : ℕ) (r : ℝ) := (1-r+r*q)/(q:ℝ)^2

theorem cells (hq : (0:ℝ) < q) (r : ℝ) (z : Letters q × Letters q) :
    pairLaw (noise q r) z = if z.1 = z.2 then hi q r else lo q r := by
  unfold pairLaw noise hi lo
  split <;> field_simp <;> ring

theorem odds (hq : (0:ℝ) < q) (hr : 0 < r) (hl : r < 1) (hs : r*q ≤ 1/20) :
    9/10 * (q:ℝ) * r ≤ Real.log (hi q r) - Real.log (lo q r) := by
  have h : 0 < 1-r := by linarith
  have hh : 0 < hi q r := by unfold hi; positivity
  have hg : 0 < lo q r := by unfold lo; positivity
  rw [← Real.log_div hh.ne' hg.ne']
  refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos (div_pos hh hg))
  rw [inv_div,le_sub_comm,div_le_iff₀ hh]
  unfold hi lo
  rw [← mul_div_assoc,div_le_div_iff_of_pos_right (by positivity : (0:ℝ) < (q:ℝ)^2)]
  have h1 : 0 ≤ r*(q:ℝ) := by positivity
  linarith only [h1,mul_le_mul_of_nonneg_right hs h1,mul_nonneg hr.le h1]

theorem entropy_window {w x y : ℝ} (hw : 0 < w)
    (hx : |w*x-1| ≤ 1/20) (hy : |w*(x-y)| ≤ 1/20) :
    Curvature w (w/8) x y := by
  intro z hz
  rw [abs_le] at hx hy
  have hu : 9/10 ≤ w*z ∧ w*z ≤ 11/10 := by
    rcases Set.mem_uIcc.mp hz with he|he <;>
      constructor <;> linarith only [hx.1,hx.2,hy.1,hy.2,
        mul_le_mul_of_nonneg_left he.1 hw.le,mul_le_mul_of_nonneg_left he.2 hw.le]
  have hz' : 0 < z := pos_of_mul_pos_right (by linarith only [hu.1] : 0 < w*z) hw.le
  refine ⟨hz',?_⟩
  rw [abs_le]
  constructor
  · apply le_of_mul_le_mul_right _ hz'
    rw [sub_mul,inv_mul_cancel₀ hz'.ne']
    linarith only [hu.1,hu.2]
  · apply le_of_mul_le_mul_right _ hz'
    rw [sub_mul,inv_mul_cancel₀ hz'.ne']
    linarith only [hu.1,hu.2]

theorem entropy_step {w x y : ℝ} (hw : 0 < w)
    (hx : |w*x-1| ≤ 1/20) (hy : |w*(x-y)| ≤ 1/20) :
    slopePhi x * (x-y) - (5/8*w)*(x-y)^2 ≤ phi x - phi y := by
  have h := (abs_le.mp (entropyTaylor (by positivity) (entropy_window hw hx hy))).2
  linarith only [h]

theorem kl_diff {A : Type} [Fintype A] {p s : A → ℝ} (hp : PosLaw p) (hs : PosLaw s)
    {b : ℝ} (hb : 0 < b) :
    KL p (fun _ => b) - KL s (fun _ => b) = ∑ z, (phi (p z) - phi (s z)) := by
  have eq {u : A → ℝ} (hu : PosLaw u) :
      KL u (fun _ => b) = (∑ z, phi (u z)) - Real.log b := by
    simp only [KL,Real.log_div (hu.1 _).ne' hb.ne',mul_sub,sum_sub_distrib,
      ← sum_mul,hu.2,one_mul,phi]
  rw [eq hp,eq hs,sub_sub_sub_cancel_right,sum_sub_distrib]

end Indicios.Refresh
end

noncomputable section
namespace Indicios.Refresh
open Finset
variable {n q : ℕ} {r : ℝ}

theorem mass_window (hq : q.Prime) (hr : 0 < r) (hl : r < 1)
    (hs : r*q ≤ 1/20) (ht : r*(q:ℝ)^4 ≤ 1/400)
    (F : Equiv.Perm (Word n q)) (i : Fin n) (z : Letters q × Letters q) :
    |(q:ℝ)^2 * pairLaw (noise q r) z - 1| ≤ 1/20 ∧
    |(q:ℝ)^2 * massGap r F i z| ≤ 1/20 := by
  have hp : (0:ℝ) < q := by exact_mod_cast hq.pos
  have hk := noise_admissible hq hr hl
  have hh : r ≤ r*q := le_mul_of_one_le_right hr.le (by exact_mod_cast hq.pos)
  constructor
  · rw [cells hp,abs_le]
    unfold hi lo
    split <;> rw [mul_div_cancel₀ _ (by positivity)] <;> constructor <;> linarith
  · have hdiag : traceGap r F i ≤ q := by
      have ha (a) : massGap r F i (a,a) ≤ 1 := by
        have hb : pairLaw (noise q r) (a,a) ≤ 1 :=
          (single_le_sum (s:=univ) (fun b _ => ((pair_pos hk).1 b).le)
            (mem_univ (a,a))).trans_eq (pair_pos hk).2
        exact (sub_le_self _ ((posMarg (coded_pos hk F) i).1 (a,a)).le).trans hb
      simpa [Letters] using sum_le_sum (s:=univ) (fun a _ => ha a)
    have h := frob_trace hq hr hl F i
    have hh' : massGap r F i z ^ 2 ≤ r := by
      apply le_of_mul_le_mul_left _ hp
      refine (mul_le_mul_of_nonneg_left
        (single_le_sum (s:=univ) (f:=fun c => massGap r F i c ^ 2)
          (fun _ _ => sq_nonneg _) (mem_univ z)) hp.le).trans ?_
      exact h.trans ((mul_le_mul_of_nonneg_left hdiag hr.le).trans_eq (mul_comm _ _))
    have hu := mul_le_mul_of_nonneg_left hh' (by positivity : 0 ≤ (q:ℝ)^4)
    have hsq : |(q:ℝ)^2 * massGap r F i z|^2 ≤ 1/400 := by
      rw [sq_abs]
      linarith only [hu,ht]
    nlinarith only [hsq]

theorem linear_sum (hq : q.Prime) (hr : 0 < r) (hl : r < 1)
    (F : Equiv.Perm (Word n q)) (i : Fin n) :
    (∑ z, slopePhi (pairLaw (noise q r) z) * massGap r F i z) =
      (Real.log (hi q r) - Real.log (lo q r)) * traceGap r F i := by
  have hp : (0:ℝ) < q := by exact_mod_cast hq.pos
  have hk := noise_admissible hq hr hl
  have hz : ∑ z, massGap r F i z = 0 := by
    rw [show massGap r F i = _ from rfl]
    unfold massGap
    rw [sum_sub_distrib,(pair_pos hk).2,(posMarg (coded_pos hk F) i).2,sub_self]
  let L := Real.log (hi q r) - Real.log (lo q r)
  have he (z : Letters q × Letters q) :
      slopePhi (pairLaw (noise q r) z) * massGap r F i z =
      slopePhi (lo q r) * massGap r F i z +
      L * (if z.1=z.2 then massGap r F i z else 0) := by
    rw [cells hp]
    unfold slopePhi L
    split <;> ring
  simp_rw [he]
  rw [sum_add_distrib,← mul_sum,hz,mul_zero,zero_add,← mul_sum,Fintype.sum_prod_type]
  simp [L,traceGap]

/-- The true lagged marginal pays a positive price for each lost diagonal match. -/
theorem row_price (hq : q.Prime) (hr : 0 < r) (hl : r < 1)
    (hs : r*q ≤ 1/20) (ht : r*(q:ℝ)^4 ≤ 1/400)
    (F : Equiv.Perm (Word n q)) (i : Fin n) :
    (q:ℝ)/4 * (r * traceGap r F i) ≤ KL (pairLaw (noise q r)) (baseLaw q) -
      KL (marg (coded (noise q r) F) i) (baseLaw q) := by
  have hp : (0:ℝ) < q := by exact_mod_cast hq.pos
  have hk := noise_admissible hq hr hl
  have h := frob_trace hq hr hl F i
  have hn : 0 ≤ r * traceGap r F i := le_trans
    (mul_nonneg hp.le (sum_nonneg fun _ _ => sq_nonneg _)) h
  have hu := mul_le_mul_of_nonneg_right (odds hp hr hl hs) (nonneg_of_mul_nonneg_right hn hr)
  rw [show baseLaw q = fun _ => (1/(q:ℝ))^2 from rfl,
    kl_diff (pair_pos hk) (posMarg (coded_pos hk F) i) (by positivity)]
  let X := pairLaw (noise q r)
  let M := massGap r F i
  refine le_trans (b:=∑ z, (slopePhi (X z)*M z - 5/8*(q:ℝ)^2*(M z)^2)) ?_ ?_
  · unfold X M
    rw [sum_sub_distrib,linear_sum hq hr hl,← mul_sum]
    linarith only [hu,mul_le_mul_of_nonneg_left h hp.le,mul_nonneg hp.le hn]
  · refine sum_le_sum fun z _ => ?_
    obtain ⟨hx,hy⟩ := mass_window hq hr hl hs ht F i z
    exact entropy_step (by positivity) hx hy

end Indicios.Refresh
end
#print axioms Indicios.Refresh.odds
#print axioms Indicios.Refresh.entropy_step
#print axioms Indicios.Refresh.row_price

end

section


noncomputable section
namespace Indicios.Refresh
open Finset
variable {n q : ℕ} {r : ℝ}

/-- For sufficiently weak correlations, every row costs a nonnegative
amount of information and each distant row costs at least a fixed amount. -/
theorem weak_far (hq : q.Prime) (hr : 0 < r) (hl : r < 1)
    (hs : r*q ≤ 1/20) (ht : r*(q:ℝ)^4 ≤ 1/400) {a : ℝ} (ha : 0 < a) :
    FarBound (noise q r) a := by
  have hp : (0:ℝ) < q := by exact_mod_cast hq.pos
  have hk := noise_admissible hq hr hl
  obtain ⟨v,hv,hb,hz⟩ := labels hp
  obtain ⟨d,hd,H⟩ := recover_symbol hq hr hl hv hb ha
  let W := ∑ b, v b ^ 2
  have hw : 0 ≤ W := sum_nonneg fun _ _ => sq_nonneg _
  let c := (q:ℝ)/4 * (d / (W+1))
  have hc : 0 < c := by unfold c; positivity
  refine ⟨c,hc,?_⟩
  intro n _ F j σ best e
  let A (i) := ¬ e i ≤ a
  have hcost : ∑ i, (if A i then c else 0) = c * ((univ.filter A).card:ℝ) := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
  change c * ((univ.filter A).card:ℝ) ≤ _
  rw [← hcost,budget,total_information hk,← sum_sub_distrib]
  refine sum_le_sum fun i _ => le_trans ?_ (row_price hq hr hl hs ht F i)
  have hn : 0 ≤ r * traceGap r F i := le_trans
    (mul_nonneg hp.le (sum_nonneg fun _ _ => sq_nonneg _)) (frob_trace hq hr hl F i)
  split
  · rename_i hfar
    have hlow : d*(q:ℝ)^n ≤ defect (noise q r) (fun x => v (F x i)) r := by
      apply le_of_not_gt
      intro h
      obtain ⟨k,t,he⟩ := H n F i h
      exact hfar ((best i k t).trans he)
    have hhi := hlow.trans (label_defect hq hr hl F i hz)
    have hl' : d ≤ W * (r * traceGap r F i) := by
      apply le_of_mul_le_mul_right _ (by positivity : 0 < (q:ℝ)^n)
      exact hhi.trans_eq (by unfold W; ring)
    unfold c
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [div_le_iff₀ (by positivity : 0 < W+1)]
    linarith only [hl',hn]
  · exact mul_nonneg (by positivity) hn

/-- One finite lag suffices to transfer the cost of all distant rows. -/
theorem pull_far {K : Kernel q} (hk : Admissible K) (t : ℕ) {a : ℝ}
    (h : FarBound (atLag K t) a) : FarBound K a := by
  obtain ⟨b,hb,H⟩ := h
  refine ⟨b/((t:ℝ)+1),by positivity,?_⟩
  intro n hn F j σ best e
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity : 0 < (t:ℝ)+1),mul_comm (budget K F)]
  exact (H n hn F j σ best).trans (lag_budget hk F t).2

theorem refresh_far (hq : q.Prime) (hr : 0 < r) (hl : r < 1)
    {a : ℝ} (ha : 0 < a) : FarBound (noise q r) a := by
  have hp : (0:ℝ) < q := by exact_mod_cast hq.pos
  let u := min ((1/20)/(q:ℝ)) ((1/400)/(q:ℝ)^4)
  have hu : 0 < u := by unfold u; positivity
  obtain ⟨t,ht⟩ := exists_pow_lt_of_lt_one hu hl
  have hs : r^(t+1) ≤ u := by
    rw [pow_succ]
    exact (mul_le_of_le_one_right (by positivity) hl.le).trans ht.le
  apply pull_far (noise_admissible hq hr hl) t
  rw [lag_noise hp]
  exact weak_far hq (by positivity) (pow_lt_one₀ hr.le hl (Nat.succ_ne_zero t))
    ((le_div_iff₀ hp).mp (hs.trans (min_le_left _ _)))
    ((le_div_iff₀ (by positivity : 0 < (q:ℝ)^4)).mp (hs.trans (min_le_right _ _))) ha

/-- Dimension-free stability for every prime alphabet and every positive
retention probability strictly below one, with arbitrary bijective recoding. -/
theorem refresh_stable (hq : q.Prime) (hr : 0 < r) (hl : r < 1) :
    Stable (noise q r) := by
  have hk := noise_admissible hq hr hl
  obtain ⟨a,ha,ha',hn⟩ := near_bound hk
  exact stable_of_two_bounds hk ha' hn (refresh_far hq hr hl ha)

end Indicios.Refresh
end
#print axioms Indicios.Refresh.weak_far
#print axioms Indicios.Refresh.pull_far
#print axioms Indicios.Refresh.refresh_far
#print axioms Indicios.Refresh.refresh_stable

end

section


noncomputable section
namespace Indicios.Refresh
open Finset
variable {n q : ℕ} {r : ℝ}

/-! Decompose the diagonal loss by the number of nonconstant factors. -/

def weight (r : ℝ) (k : ℕ) := r + (1-r) * (0:ℝ)^k - r^k

theorem weight_le (hr : 0 < r) (hl : r ≤ 1/2) (k : ℕ) :
    r * weight (1/2) k ≤ weight r k := by
  by_cases e : k = 0
  · simp [weight,e]
  by_cases e' : k = 1
  · simp [weight,e']
  obtain ⟨l,hl'⟩ := Nat.exists_eq_add_of_le (show 2 ≤ k by omega)
  have hu : r^k ≤ r^2 := by
    rw [hl',pow_add]
    exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ hr.le (by linarith))
  simp only [weight,zero_pow e,mul_zero,add_zero]
  linarith only [hu,mul_le_mul_of_nonneg_left hl hr.le,
    show 0 ≤ r*(1/2)^k by positivity]

theorem noise_one (f : Word n q → ℝ) (x : Word n q) :
    mv (prodK (noise q 1) n) f x = f x := by
  have h (y) : prodK (noise q 1) n x y = if x = y then 1 else 0 := by
    simpa only [band_expansion,one_pow,one_mul] using resolution x y
  simp [mv,h,ite_mul]

theorem mass_expand (hp : (0:ℝ) < q) (r : ℝ) (F : Equiv.Perm (Word n q))
    (i : Fin n) (b : Letters q) :
    let f x := delta (F x i) b
    (q:ℝ)^n * massGap r F i (b,b) =
      ∑ S : Finset (Fin n), weight r S.card * ∑ x, f x * mv (band S) f x := by
  intro f
  have hz (x) : mv (prodK (noise q 0) n) f x = (q:ℝ)⁻¹ := by
    have hs : ∑ y, f y = (q:ℝ)^n * (q:ℝ)⁻¹ := by
      simpa [delta,f] using balanced hp F i (fun c => delta c b)
    simp [mv,prodK,noise,← mul_sum,hs,hp.ne',← mul_assoc]
  have hu (x) : residual r F i x b =
      r*mv (prodK (noise q 1) n) f x + (1-r)*mv (prodK (noise q 0) n) f x -
        mv (prodK (noise q r) n) f x := by
    rw [noise_one,hz]
    unfold residual mv f
    congr 1
    unfold noise delta
    ring
  have eq : (q:ℝ)^n * massGap r F i (b,b) =
      r*(∑ x, f x * mv (prodK (noise q 1) n) f x) +
      (1-r)*(∑ x, f x * mv (prodK (noise q 0) n) f x) -
      (∑ x, f x * mv (prodK (noise q r) n) f x) := by
    rw [← test_residual hp,mul_sum,mul_sum,← sum_add_distrib,← sum_sub_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [hu]
    change f x * _ = _
    ring
  rw [eq,expand_right,expand_right,expand_right,mul_sum,mul_sum,← sum_add_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun S _ => ?_
  rw [one_pow,weight]
  ring

theorem compare_trace (hp : (0:ℝ) < q) (hr : 0 < r) (hl : r ≤ 1/2)
    (F : Equiv.Perm (Word n q)) (i : Fin n) :
    r * traceGap (1/2) F i ≤ traceGap r F i := by
  unfold traceGap
  rw [mul_sum]
  refine sum_le_sum fun b _ => ?_
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < (q:ℝ)^n)
  rw [mul_left_comm,mass_expand hp,mass_expand hp,mul_sum]
  refine sum_le_sum fun S _ => ?_
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right (weight_le hr hl _)
  have e := dual_mv (Q := band S) (fun x => delta (F x i) b) (band_symm S)
    (c := 1) (fun x y => by rw [one_mul,band_square hp])
  rw [one_mul] at e
  rw [← e]
  exact sum_nonneg fun x _ => mul_self_nonneg _

end Indicios.Refresh
end

noncomputable section
namespace Indicios.Refresh
open Finset
variable {n q : ℕ} {r : ℝ}

theorem entropy_upper {A : Type} [Fintype A] {p s : A → ℝ} (hp : PosLaw p) (hs : PosLaw s)
    {b : ℝ} (hb : 0 < b) :
    KL p (fun _ => b) - KL s (fun _ => b) ≤ ∑ z, slopePhi (p z) * (p z-s z) := by
  rw [kl_diff hp hs hb]
  have he : (∑ z, slopePhi (p z) * (p z-s z)) - (∑ z, (phi (p z)-phi (s z))) =
      KL s p + ((∑ z, p z) - ∑ z, s z) := by
    rw [← sum_sub_distrib,← sum_sub_distrib,KL,← sum_add_distrib]
    refine sum_congr rfl fun z _ => ?_
    rw [Real.log_div (hs.1 z).ne' (hp.1 z).ne']
    unfold slopePhi phi
    ring
  rw [hp.2,hs.2,sub_self,add_zero] at he
  apply sub_nonneg.mp
  rw [he]
  exact KL_nonneg hs hp

def rowLoss (r : ℝ) (F : Equiv.Perm (Word n q)) (i : Fin n) :=
  KL (pairLaw (noise q r)) (baseLaw q) - KL (marg (coded (noise q r) F) i) (baseLaw q)

theorem anchor_upper (hq : q.Prime) (F : Equiv.Perm (Word n q)) (i : Fin n) :
    rowLoss (1/2) F i ≤ q * traceGap (1/2) F i := by
  have hp : (0:ℝ) < q := by exact_mod_cast hq.pos
  have hr : (0:ℝ) < 1/2 := by norm_num
  have hl : (1:ℝ)/2 < 1 := by norm_num
  have hk := noise_admissible hq hr hl
  have hn : 0 ≤ traceGap (1/2) F i :=
    nonneg_of_mul_nonneg_right ((mul_nonneg hp.le
      (sum_nonneg fun _ _ => sq_nonneg _)).trans (frob_trace hq hr hl F i)) hr
  have hh : 0 < hi q (1/2) := by unfold hi; norm_num; positivity
  have hg : 0 < lo q (1/2) := by unfold lo; norm_num; positivity
  have he : hi q (1/2) / lo q (1/2) = 1 + q := by
    unfold hi lo
    field_simp
    ring
  have h := entropy_upper (pair_pos hk) (posMarg (coded_pos hk F) i)
    (b := (1/(q:ℝ))^2) (by positivity)
  refine h.trans ?_
  rw [show (∑ z, slopePhi (pairLaw (noise q (1/2)) z) *
    (pairLaw (noise q (1/2)) z - marg (coded (noise q (1/2)) F) i z)) = _
    from linear_sum hq hr hl F i]
  apply mul_le_mul_of_nonneg_right _ hn
  rw [← Real.log_div hh.ne' hg.ne',he]
  exact (Real.log_le_sub_one_of_pos (by positivity)).trans_eq (by ring)

theorem weak_compare (hq : q.Prime) (hr : 0 < r) (hl : r ≤ 1/2)
    (hs : r*q ≤ 1/20) (ht : r*(q:ℝ)^4 ≤ 1/400) (F : Equiv.Perm (Word n q)) :
    r^2/4 * budget (noise q (1/2)) F ≤ budget (noise q r) F := by
  have hp : (0:ℝ) < q := by exact_mod_cast hq.pos
  have hl' : r < 1 := by linarith
  have eq (u : ℝ) (h : Admissible (noise q u)) :
      budget (noise q u) F = ∑ i, rowLoss u F i := by
    rw [budget,total_information h,← sum_sub_distrib]
    rfl
  rw [eq _ (noise_admissible hq (by norm_num) (by norm_num)),
    eq _ (noise_admissible hq hr hl'),mul_sum]
  refine sum_le_sum fun i _ => ?_
  refine (mul_le_mul_of_nonneg_left (anchor_upper hq F i) (by positivity : 0 ≤ r^2/4)).trans ?_
  refine le_trans ?_ (row_price hq hr hl' hs ht F i)
  linarith only [mul_le_mul_of_nonneg_left (compare_trace hp hr hl F i)
    (show 0 ≤ (q:ℝ)*r by positivity)]

end Indicios.Refresh
end
#print axioms Indicios.Refresh.mass_expand
#print axioms Indicios.Refresh.compare_trace
#print axioms Indicios.Refresh.weak_compare

end

section


noncomputable section
namespace Indicios.Refresh
open Finset
variable {n q : ℕ} {r : ℝ}

theorem first_crossing (hr : 0 < r) (hl : r < 1) {u : ℝ} (hu : 0 < u) (hu' : u < 1) :
    ∃ t : ℕ, r^(t+1) ≤ u ∧ u*r ≤ r^(t+1) ∧ ((t:ℝ)+1)*u*(1-r) ≤ 1 := by
  have ex := exists_pow_lt_of_lt_one hu hl
  obtain ⟨t,ht⟩ : ∃ t, Nat.find ex = t+1 := by
    cases he : Nat.find ex with
    | zero =>
      have hs := Nat.find_spec ex
      rw [he,pow_zero] at hs
      exact (lt_asymm hu' hs).elim
    | succ t => exact ⟨t,rfl⟩
  have h0 : u ≤ r^t := le_of_not_gt (Nat.find_min ex (show t < Nat.find ex by omega))
  have hs : r^(t+1) < u := ht ▸ Nat.find_spec ex
  refine ⟨t,hs.le,by rw [pow_succ]; exact mul_le_mul_of_nonneg_right h0 hr.le,?_⟩
  have hsum : ((t:ℝ)+1)*u ≤ ∑ i ∈ range (t+1), r^i := by
    have hb (i) (hi : i ∈ range (t+1)) : u ≤ r^i :=
      h0.trans (pow_le_pow_of_le_one hr.le hl.le (Nat.le_of_lt_succ (mem_range.mp hi)))
    simpa using sum_le_sum hb
  have h := mul_le_mul_of_nonneg_right hsum (sub_nonneg.mpr hl.le)
  rw [geom_sum_mul_of_le_one hl.le] at h
  exact h.trans (sub_le_self _ (by positivity))

def cutoff (q : ℕ) := min (1/2:ℝ) (min ((1/20)/(q:ℝ)) ((1/400)/(q:ℝ)^4))

theorem cutoff_ok (hp : (0:ℝ) < q) : 0 < cutoff q ∧ cutoff q ≤ 1/2 := by
  unfold cutoff
  exact ⟨by positivity,min_le_left _ _⟩

/-- Quantitative comparison, independent of both the code and its length. -/
theorem compare_budget (hq : q.Prime) (hr : 0 < r) (hl : r < 1)
    (F : Equiv.Perm (Word n q)) :
    (cutoff q)^3/4 * r^2 * (1-r) * budget (noise q (1/2)) F ≤ budget (noise q r) F := by
  have hp : (0:ℝ) < q := by exact_mod_cast hq.pos
  have hk := noise_admissible hq hr hl
  obtain ⟨hu,hu'⟩ := cutoff_ok hp
  obtain ⟨t,ht,ht',ht''⟩ := first_crossing hr hl hu (by linarith)
  have hb := (lag_budget hk F t).2
  rw [lag_noise hp] at hb
  have h1 : r^(t+1) ≤ (1/20)/(q:ℝ) := ht.trans
    ((min_le_right _ _).trans (min_le_left _ _))
  have h2 : r^(t+1) ≤ (1/400)/(q:ℝ)^4 := ht.trans
    ((min_le_right _ _).trans (min_le_right _ _))
  have h3 := weak_compare hq (by positivity) (ht.trans hu')
    ((le_div_iff₀ hp).mp h1) ((le_div_iff₀ (by positivity)).mp h2) F
  have hn := budget_nonneg (noise_admissible hq (r:=1/2) (by norm_num) (by norm_num)) F
  have h4 := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) ht' 2) (by norm_num : (0:ℝ) ≤ 4)) hn
  have h5 := mul_le_mul_of_nonneg_left (h4.trans (h3.trans hb))
    (mul_nonneg hu.le (sub_nonneg.mpr hl.le))
  linarith only [h5,mul_le_mul_of_nonneg_right ht'' (budget_nonneg hk F)]

/-- A single constant for an entire continuum of channels over a prime
alphabet. The visible factor accounts for degeneration at both endpoints. -/
theorem uniform_stability (hq : q.Prime) :
    ∃ c : ℝ, 0 < c ∧ ∀ r : ℝ, 0 < r → r < 1 → ∀ n : ℕ, 0 < n →
      ∀ F : Equiv.Perm (Word n q), ∃ (π : Equiv.Perm (Fin n))
        (σ : Fin n → Equiv.Perm (Letters q)),
        c * r^2 * (1-r) * errors F π σ ≤ budget (noise q r) F := by
  have hp : (0:ℝ) < q := by exact_mod_cast hq.pos
  have hu := (cutoff_ok hp).1
  obtain ⟨b,hb,H⟩ := refresh_stable hq (r:=1/2) (by norm_num) (by norm_num)
  refine ⟨(cutoff q)^3/4*b,by positivity,?_⟩
  intro r hr hl n hn F
  obtain ⟨π,σ,h⟩ := H n hn F
  refine ⟨π,σ,?_⟩
  have h' := mul_le_mul_of_nonneg_left h
    (show 0 ≤ (cutoff q)^3/4 * r^2 * (1-r) from
      mul_nonneg (by positivity) (sub_nonneg.mpr hl.le))
  exact le_trans (le_of_eq (by ring)) (h'.trans (compare_budget hq hr hl F))

end Indicios.Refresh
end
#print axioms Indicios.Refresh.first_crossing
#print axioms Indicios.Refresh.compare_budget
#print axioms Indicios.Refresh.uniform_stability

end

section


noncomputable section
namespace Indicios.Refresh
open Finset
variable {n q : ℕ} {r : ℝ}

/-- A two-site recoding in which the first symbol controls a transposition. -/
def toggle (a b : Letters q) (x : Word 2 q) (j : Fin 2) : Letters q :=
  if j=0 then x 0 else if x 0=a then Equiv.swap a b (x j) else x j

theorem toggle_twice (a b : Letters q) (x : Word 2 q) : toggle a b (toggle a b x) = x := by
  funext j
  by_cases h : j = 0
  · simp [toggle,h]
  · by_cases e : x 0 = a <;> simp [toggle,h,e]

def controlled (a b : Letters q) : Equiv.Perm (Word 2 q) :=
  ⟨toggle a b,toggle a b,toggle_twice a b,toggle_twice a b⟩

theorem forced_error (a b : Letters q) (hab : b ≠ a)
    (π : Equiv.Perm (Fin 2)) (σ : Fin 2 → Equiv.Perm (Letters q)) :
    1 ≤ (q:ℝ)^2 * errors (controlled a b) π σ := by
  have hq : (0:ℝ) < q := by exact_mod_cast Nat.zero_lt_of_lt a.isLt
  let F := controlled a b
  have bad : ∃ x, F x 1 ≠ σ 1 (x (π 1)) := by
    by_contra! e
    have e' (x : Word 2 q) : toggle a b x 1 = σ 1 (x (π 1)) := e x
    have e1 := e' (fun j => if j = 0 then b else a)
    by_cases h : π 1 = 0
    · have e2 := e' (fun _ => b)
      simp [toggle,hab,h] at e1 e2
      exact hab (e2.trans e1.symm)
    · have e2 := e' (fun _ => a)
      simp [toggle,hab,h] at e1 e2
      exact hab (e2.trans e1.symm)
  obtain ⟨x,hx⟩ := bad
  rw [errors,mul_div_cancel₀ _ (by positivity)]
  let g (y : Word 2 q) (i : Fin 2) : ℝ := if F y i = σ i (y (π i)) then 0 else 1
  have hn (y i) : 0 ≤ g y i := by unfold g; split <;> norm_num
  have h1 : 1 = g x 1 := (if_neg hx).symm
  refine h1.le.trans ?_
  exact (single_le_sum (s:=univ) (f:=g x) (fun i _ => hn x i) (mem_univ 1)).trans
    (single_le_sum (s:=univ) (f:=fun y => ∑ i, g y i)
      (fun y _ => sum_nonneg fun i _ => hn y i) (mem_univ x))

theorem info_upper (hq : q.Prime) (hr : 0 < r) (hl : r < 1) :
    KL (pairLaw (noise q r)) (baseLaw q) ≤ ((q:ℝ)-1) * r^2 := by
  have hp : (0:ℝ) < q := by exact_mod_cast hq.pos
  have h := pair_pos (noise_admissible hq hr hl)
  let p := pairLaw (noise q r)
  let g (z : Letters q × Letters q) := p z * (p z / baseLaw q z - 1)
  have h1 : KL p (baseLaw q) ≤ ∑ z, g z :=
    sum_le_sum fun z _ => mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (div_pos (h.1 z) ((base_pos hq).1 z))) (h.1 z).le
  refine h1.trans (le_of_eq ?_)
  let w (y : ℝ) := y * (y / (1/(q:ℝ))^2 - 1)
  have eq (a b : Letters q) : g (a,b) = w (lo q r) +
      (if a=b then w (hi q r) - w (lo q r) else 0) := by
    unfold g p w
    rw [cells hp]
    simp only [baseLaw]
    split <;> ring
  rw [Fintype.sum_prod_type]
  simp only [eq,sum_add_distrib,sum_ite_eq,mem_univ,ite_true,sum_const,card_univ,
    Letters,Fintype.card_fin,nsmul_eq_mul]
  unfold w hi lo
  field_simp
  ring

theorem two_site_upper (hq : q.Prime) :
    ∃ F : Equiv.Perm (Word 2 q), ∀ r : ℝ, 0 < r → r < 1 →
      ∀ (π : Equiv.Perm (Fin 2)) (σ : Fin 2 → Equiv.Perm (Letters q)),
        1 ≤ (q:ℝ)^2 * errors F π σ ∧
        budget (noise q r) F ≤ 2 * ((q:ℝ)-1) * r^2 := by
  haveI : NeZero q := ⟨hq.ne_zero⟩
  let b : Letters q := finRotate q 0
  let F := controlled 0 b
  refine ⟨F,?_⟩
  intro r hr hl π σ
  refine ⟨forced_error 0 b (noFixed hq.one_lt 0) π σ,?_⟩
  have hk := noise_admissible hq hr hl
  have hn := sum_nonneg (s:=univ) fun i _ => KL_nonneg
    (posMarg (coded_pos hk F) i) (base_pos hq)
  rw [budget,total_information hk,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  norm_num only [Nat.cast_ofNat]
  linarith only [hn,info_upper hq hr hl]

end Indicios.Refresh
end

noncomputable section
namespace Indicios.Refresh
open Finset
variable {n q : ℕ} {r : ℝ}

/-- Nonnegative constants valid in every dimension. -/
def constants (q : ℕ) (r : ℝ) : Set ℝ :=
  {c | 0 ≤ c ∧ ∀ n : ℕ, 0 < n → ∀ F : Equiv.Perm (Word n q),
    ∃ (π : Equiv.Perm (Fin n)) (σ : Fin n → Equiv.Perm (Letters q)),
      c * errors F π σ ≤ budget (noise q r) F}

def optimum (q : ℕ) (r : ℝ) := sSup (constants q r)

theorem optimal_rate (hq : q.Prime) :
    ∃ c : ℝ, 0 < c ∧ ∀ r : ℝ, 0 < r → r < 1 →
      c * r^2 * (1-r) ≤ optimum q r ∧
      optimum q r ≤ 2 * ((q:ℝ)-1) * q^2 * r^2 := by
  obtain ⟨c,hc,H⟩ := uniform_stability hq
  obtain ⟨F,G⟩ := two_site_upper hq
  refine ⟨c,hc,?_⟩
  intro r hr hl
  have low : c * r^2 * (1-r) ∈ constants q r :=
    ⟨mul_nonneg (by positivity) (sub_nonneg.mpr hl.le), H r hr hl⟩
  have high (b : ℝ) (hb : b ∈ constants q r) : b ≤ 2 * ((q:ℝ)-1) * q^2 * r^2 := by
    obtain ⟨π,σ,he⟩ := hb.2 2 (by decide) F
    obtain ⟨hm,hu⟩ := G r hr hl π σ
    have h1 := mul_le_mul_of_nonneg_left hm hb.1
    have h2 := mul_le_mul_of_nonneg_left (he.trans hu) (sq_nonneg (q:ℝ))
    linarith only [h1,h2]
  exact ⟨le_csSup ⟨_,fun b hb => high b hb⟩ low, csSup_le ⟨_,low⟩ high⟩

/-- Matching polynomial order as the retention probability tends to zero. -/
theorem sharp_quadratic (hq : q.Prime) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ r : ℝ, 0 < r → r ≤ 1/2 →
      A * r^2 ≤ optimum q r ∧ optimum q r ≤ B * r^2 := by
  have hp : (1:ℝ) < q := by exact_mod_cast hq.one_lt
  obtain ⟨c,hc,H⟩ := optimal_rate hq
  have hh : (0:ℝ) < q - 1 := sub_pos.mpr hp
  refine ⟨c/2,2*((q:ℝ)-1)*q^2,by positivity,by positivity,?_⟩
  intro r hr hl
  obtain ⟨h1,h2⟩ := H r hr (by linarith)
  refine ⟨le_trans ?_ h1,h2⟩
  linarith only [mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ c*r^2)]

end Indicios.Refresh
end
#print axioms Indicios.Refresh.forced_error
#print axioms Indicios.Refresh.info_upper
#print axioms Indicios.Refresh.two_site_upper
#print axioms Indicios.Refresh.optimal_rate
#print axioms Indicios.Refresh.sharp_quadratic

end

section


noncomputable section
namespace Indicios.Rigidity
open Finset
variable {q n : ℕ}

/-- Every atom of a table on a slice has multiplicity divisible by the
size of the other input block. The slice itself need not have prime size. -/
def IntegralLaw {A B : Type} [Fintype A] [Fintype B] (H : A → B → ℝ) : Prop :=
  ∀ c : ℝ, Fintype.card B ∣ (∑ a, ∑ z, if H a z = c then 1 else (0:ℕ))

variable {A B : Type} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]

def Flat (f : A → ℝ) : Prop := ∀ a b, f a = f b

/-- The entire dependence on the other block disappears. If the slice
has the full size q, a nonconstant first summand suffices instead. -/
theorem prime_fiber (hq : q.Prime) (size : Fintype.card B = q^n)
    (f : A → ℝ) (g : B → ℝ) (ha : Fintype.card A ≤ q)
    (active : Fintype.card A < q ∨ ¬ Flat f)
    (law : IntegralLaw (fun a z => f a + g z)) : Flat g := by
  classical
  obtain ⟨a,_,af⟩ := exists_min_image univ f univ_nonempty
  obtain ⟨z,_,zg⟩ := exists_min_image univ g univ_nonempty
  let s := univ.filter (fun i => f i = f a)
  let t := univ.filter (fun j => g j = g z)
  have hpos : 0 < s.card := card_pos.mpr ⟨a,by simp [s]⟩
  have hlt : s.card < q := by
    by_contra! he
    have eq : s = univ := eq_of_subset_of_card_le (subset_univ s)
      (by rw [card_univ]; exact ha.trans he)
    have hh (i) : f i = f a := (mem_filter.mp (show i ∈ s by rw [eq]; exact mem_univ i)).2
    rcases active with h|h
    · rw [eq,card_univ] at he; omega
    · exact h fun i j => (hh i).trans (hh j).symm
  have hm (i j) : f i + g j = f a + g z ↔ f i = f a ∧ g j = g z := by
    constructor
    · intro e
      constructor <;> linarith only [e,af i (mem_univ _),zg j (mem_univ _)]
    · rintro ⟨h1,h2⟩; rw [h1,h2]
  have count : Fintype.card B ∣ s.card * t.card := by
    have h := law (f a + g z)
    have he (i j) : (if f i + g j = f a + g z then 1 else (0:ℕ)) =
        (if f i = f a then 1 else 0) * (if g j = g z then 1 else 0) := by
      simp only [hm]
      split_ifs <;> simp_all only [and_true,true_and,not_true_eq_false,zero_mul,
        mul_zero,mul_one,not_false_eq_true,and_false,false_and]
    simp only [he,← mul_sum,← sum_mul,← sum_filter,sum_const,smul_eq_mul,mul_one] at h
    exact h
  have cop : Nat.Coprime (Fintype.card B) s.card := by
    rw [size]
    exact Nat.Coprime.pow_left _ (hq.coprime_iff_not_dvd.mpr
      fun h => (not_le_of_gt hlt) (Nat.le_of_dvd hpos h))
  have hle := Nat.le_of_dvd (show 0 < t.card from card_pos.mpr ⟨z,by simp [t]⟩)
    (cop.dvd_of_dvd_mul_left count)
  have eq : t = univ := eq_of_subset_of_card_le (subset_univ t) (by simpa using hle)
  have hh (j) : g j = g z := (mem_filter.mp (show j ∈ t by rw [eq]; exact mem_univ j)).2
  exact fun i j => (hh i).trans (hh j).symm

end Indicios.Rigidity
end

noncomputable section
namespace Indicios.Rigidity
open Finset
variable {q n : ℕ}

variable {B : Type} [Fintype B] [Nonempty B]

/-- At or above the top eigenvalue, a strictly averaging positive
operator cannot have a nonconstant eigenfunction. -/
theorem max_principle {P : B → B → ℝ} (hp : ∀ x, PosLaw (P x)) (f : B → ℝ)
    {μ l : ℝ} (hm : 0 < μ) (hl : μ ≤ l)
    (hf : ∀ x, μ * mv P f x = l * f x) : Flat f := by
  classical
  obtain ⟨a,_,h⟩ := exists_max_image univ f univ_nonempty
  obtain ⟨b,_,k⟩ := exists_min_image univ f univ_nonempty
  have hn : f b ≤ f a := h b (mem_univ _)
  by_cases eq : f b = f a
  · intro i j
    linarith only [eq,h i (mem_univ _),h j (mem_univ _),k i (mem_univ _),k j (mem_univ _)]
  have hlt := lt_of_le_of_ne hn eq
  have hu : mv P f a < f a := by
    have he : (∑ i, P a i * f a) = f a := by rw [← sum_mul,(hp a).2,one_mul]
    exact lt_of_lt_of_eq (sum_lt_sum
      (fun i hi => mul_le_mul_of_nonneg_left (h i hi) ((hp a).1 i).le)
      ⟨b,mem_univ _,mul_lt_mul_of_pos_left hlt ((hp a).1 b)⟩) he
  have hd : f b ≤ mv P f b := by
    have he : (∑ i, P b i * f b) = f b := by rw [← sum_mul,(hp b).2,one_mul]
    exact he.symm.le.trans (sum_le_sum
      (fun i hi => mul_le_mul_of_nonneg_left (k i hi) ((hp b).1 i).le))
  exfalso
  linarith only [hf a,hf b,mul_lt_mul_of_pos_left hu hm,
    mul_le_mul_of_nonneg_left hd hm.le,mul_le_mul_of_nonneg_right hl (sub_nonneg.mpr hn)]

variable {K : Kernel q}

/-- A normalized resolution of the identity into left eigenvectors.
The finite spectral theorem supplies it for a symmetric definite K. -/
structure Frame (K : Kernel q) where
  val : Letters q → ℝ
  vec : Letters q → Letters q → ℝ
  pos : ∀ s, 0 < val s
  eig : ∀ s b, (∑ a, vec s a * K a b) = val s * vec s b
  resolve : ∀ a b, (∑ s, vec s a * vec s b) = if a=b then 1 else 0

def mode (D : Frame K) (H : Letters q → B → ℝ) (s : Letters q) (z : B) :=
  ∑ a, D.vec s a * H a z

def JointEigen (K : Kernel q) (P : B → B → ℝ) (l : ℝ)
    (H : Letters q → B → ℝ) : Prop :=
  ∀ a z, (∑ b, K a b * ∑ y, P z y * H b y) = l * H a z

omit [Fintype B] [Nonempty B] in
theorem reconstruct (D : Frame K) (H : Letters q → B → ℝ) (a : Letters q) (z : B) :
    (∑ s, D.vec s a * mode D H s z) = H a z := by
  simp only [mode,mul_sum,← mul_assoc]
  rw [sum_comm]
  simp [← sum_mul,D.resolve,ite_mul]

omit [Nonempty B] in
theorem mode_eigen (D : Frame K) {P : B → B → ℝ} {H : Letters q → B → ℝ}
    {l : ℝ} (he : JointEigen K P l H) (s : Letters q) (z : B) :
    D.val s * mv P (mode D H s) z = l * mode D H s z := by
  have eq := sum_congr (s₁:=univ) (s₂:=univ) rfl
    (fun a _ => congrArg (fun x => D.vec s a * x) (he a z))
  calc
    _ = ∑ b, (∑ a, D.vec s a * K a b) * ∑ y, P z y * H b y := by
      simp only [D.eig,mv,mode,mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    _ = ∑ a, D.vec s a * (l * H a z) := by
      refine Eq.trans ?_ eq
      simp only [sum_mul]
      rw [sum_comm]
      refine sum_congr rfl fun _ _ => ?_
      rw [mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    _ = _ := by simp only [mode,mul_sum]; exact sum_congr rfl fun _ _ => by ring

/-- Split along one selected input. No spectral hypothesis on the rest
is needed. Interactions involving higher modes are constant on each class. -/
theorem slice_split (D : Frame K) {P : B → B → ℝ} (hp : ∀ z, PosLaw (P z))
    {H : Letters q → B → ℝ} {l : ℝ} (he : JointEigen K P l H)
    {A : Type} [Nonempty A] (e : A → Letters q)
    (classes : ∀ s, l < D.val s → ∀ a b, D.vec s (e a) = D.vec s (e b)) :
    ∃ (f : A → ℝ) (g : B → ℝ), ∀ a z, H (e a) z = f a + g z := by
  obtain ⟨a₀⟩ := ‹Nonempty A›
  obtain ⟨z₀⟩ := ‹Nonempty B›
  refine ⟨fun a => H (e a) z₀ - H (e a₀) z₀,H (e a₀),?_⟩
  intro a z
  simp only [← reconstruct D H,← sum_sub_distrib,← sum_add_distrib]
  refine sum_congr rfl fun s _ => ?_
  rcases lt_or_ge l (D.val s) with h|h
  · rw [classes s h a a₀,sub_self,zero_add]
  · have hh := max_principle hp _ (D.pos s) h (mode_eigen D he s)
    rw [hh z z₀]; ring

end Indicios.Rigidity
end

noncomputable section
namespace Indicios.Rigidity
open Finset
variable {q n : ℕ}

variable {K : Kernel q} {B : Type} [Fintype B] [Nonempty B]
  {P : B → B → ℝ} {H : Letters q → B → ℝ} {l : ℝ}

/-- On a proper class of an already matched symbol, an atom law from
one uniform symbol rules out all extra inputs, even at a resonance. -/
theorem no_resonance (hq : q.Prime) (size : Fintype.card B = q^n)
    (D : Frame K) (hp : ∀ z, PosLaw (P z)) (he : JointEigen K P l H)
    {A : Type} [Fintype A] [Nonempty A] (e : A → Letters q)
    (ha : Fintype.card A < q)
    (classes : ∀ s, l < D.val s → ∀ a b, D.vec s (e a) = D.vec s (e b))
    (law : IntegralLaw (fun a z => H (e a) z)) : ∀ a, Flat (H (e a)) := by
  obtain ⟨f,g,h⟩ := slice_split D hp he e classes
  simp only [h] at law
  have hg := prime_fiber hq size f g ha.le (Or.inl ha) law
  intro a x y
  rw [h,h,hg x y]

/-- At the first level one can start with any active input. -/
theorem first_mode (hq : q.Prime) (size : Fintype.card B = q^n)
    (D : Frame K) (hp : ∀ z, PosLaw (P z)) (he : JointEigen K P l H)
    (top : ∀ s, l < D.val s → Flat (D.vec s)) (law : IntegralLaw H)
    (active : ∃ a b z, H a z ≠ H b z) : ∀ a, Flat (H a) := by
  haveI : NeZero q := ⟨hq.ne_zero⟩
  obtain ⟨f,g,h⟩ := slice_split D hp he id (fun s hs => top s hs)
  simp only [id_eq] at h
  have hf : ¬ Flat f := by
    obtain ⟨a,b,z,hne⟩ := active
    intro eq
    exact hne (by rw [h,h,eq a b])
  have law' : IntegralLaw (fun a z => f a + g z) := by
    simp_rw [← h]
    exact law
  have hg := prime_fiber hq size f g (by simp [Letters]) (Or.inr hf) law'
  intro a x y
  rw [h,h,hg x y]

/-- Once the rest is removed, the retained function is a one-site
eigenvector for the original eigenvalue. -/
theorem descend (hp : ∀ z, PosLaw (P z)) (he : JointEigen K P l H)
    (rigid : ∀ a, Flat (H a)) :
    ∃ f : Letters q → ℝ, (∀ a z, H a z = f a) ∧ ∀ a, mv K f a = l * f a := by
  obtain ⟨z⟩ := ‹Nonempty B›
  refine ⟨fun a => H a z,fun a y => rigid a y z,?_⟩
  intro a
  have eh (b) : (∑ y, P z y * H b y) = H b z := by
    have h (y) : H b y = H b z := rigid b y z
    simp_rw [h,← sum_mul,(hp z).2,one_mul]
  have e := he a z
  simp_rw [eh] at e
  exact e

omit [Nonempty B] in
/-- The integrality hypothesis uses the joint law of an old class and
a new value. It does not require independence of an output and other inputs. -/
theorem integral_of_counts {A C : Type} [Fintype A] [Fintype C]
    (u : A → B → ℝ) (v : C → ℝ)
    (counts : ∀ t, (∑ a, ∑ z, if u a z = t then 1 else (0:ℕ)) =
      Fintype.card B * (∑ c, if v c = t then 1 else (0:ℕ))) :
    IntegralLaw u := fun t => ⟨_, counts t⟩

end Indicios.Rigidity
end
#print axioms Indicios.Rigidity.prime_fiber
#print axioms Indicios.Rigidity.max_principle
#print axioms Indicios.Rigidity.mode_eigen
#print axioms Indicios.Rigidity.slice_split
#print axioms Indicios.Rigidity.no_resonance
#print axioms Indicios.Rigidity.first_mode
#print axioms Indicios.Rigidity.descend

end

section


noncomputable section
namespace Indicios.Rigidity
open Finset
variable {q n : ℕ}
variable {K : Kernel q}

/-- Residual energy per uniformly drawn input word, using the actual row kernel. -/
def energy (K : Kernel q) (F : Equiv.Perm (Word n q)) (i : Fin n) :=
  errEnergy K F i (projected K F i) / (q:ℝ)^n

theorem energy_nonneg (K : Kernel q) (F : Equiv.Perm (Word n q)) (i : Fin n) :
    0 ≤ energy K F i := div_nonneg
      (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (by positivity)

theorem projection_orthogonal (hp : (0:ℝ) < q) (K : Kernel q)
    (F : Equiv.Perm (Word n q)) (i : Fin n) (f : Kernel q) :
    (∑ x, ∑ b, (marg (future K F x) i b - projected K F i (F x i) b) * f (F x i) b) = 0 := by
  let S := projected K F i
  have e (x) : (∑ b, marg (future K F x) i b * f (F x i) b) =
      ∑ y, prodK K n x y * f (F x i) (F y i) := by
    unfold marg
    rw [push_expect,← Equiv.sum_comp F]
    simp [future]
  have h := pair_test K F i (fun z => f z.1 z.2)
  rw [Fintype.sum_prod_type] at h
  simp only [sub_mul,sum_sub_distrib,e]
  rw [sub_eq_zero,balanced hp F i (fun a => ∑ b, S a b * f a b)]
  apply mul_left_cancel₀ (by positivity : ((q:ℝ)^n)⁻¹ ≠ 0)
  rw [← h,← mul_assoc,← mul_assoc,inv_mul_cancel₀ (by positivity),one_mul]
  simp only [S,projected,mul_sum,← mul_assoc,inv_mul_cancel₀ hp.ne',one_mul]

theorem projection_best (hp : (0:ℝ) < q) (K : Kernel q) (F : Equiv.Perm (Word n q))
    (i : Fin n) (R : Kernel q) : errEnergy K F i (projected K F i) ≤ errEnergy K F i R := by
  let S := projected K F i
  have ho := projection_orthogonal hp K F i (fun a b => 2*(S a b-R a b))
  rw [← add_zero (errEnergy _ _ _ _),← ho]
  unfold errEnergy
  rw [← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  rw [← sum_add_distrib]
  exact sum_le_sum fun b _ => by
    unfold S
    linarith only [sq_nonneg (projected K F i (F x i) b-R (F x i) b)]

theorem projected_cost (hk : Admissible K) (F : Equiv.Perm (Word n q)) :
    ∑ i, energy K F i ≤ 4 * budget K F := by
  have hp : (0:ℝ) < q := by exact_mod_cast hk.prime.pos
  obtain ⟨R,hR⟩ := costEnergy hk F
  unfold energy
  rw [← sum_div,div_le_iff₀ (by positivity : 0 < (q:ℝ)^n)]
  exact (sum_le_sum fun i _ => projection_best hp K F i (R i)).trans
    (hR.trans_eq (by ring))

end Indicios.Rigidity
end

noncomputable section
namespace Indicios.Rigidity
open Finset
variable {q n : ℕ}
variable {K : Kernel q}

/-- A uniform gap at one lag for every sufficiently invariant distant row.
The convention for t here is t+1 transitions. -/
def SingleLag (K : Kernel q) (a : ℝ) : Prop :=
  ∃ (t : ℕ) (c d : ℝ), 0 < c ∧ 0 < d ∧
    ∀ (n : ℕ) (F : Equiv.Perm (Word n q)) (i : Fin n),
      (∀ j σ, a < rowErr F i j σ) → energy K F i < d → c ≤ lagGap K F t i

theorem bound_kl (hq : q.Prime) {p : Letters q × Letters q → ℝ} (h : PosLaw p) :
    KL p (baseLaw q) ≤ (q:ℝ)^2 := by
  have hp : (0:ℝ) < q := by exact_mod_cast hq.pos
  calc
    _ ≤ ∑ z, p z * (q:ℝ)^2 := by
      refine sum_le_sum fun z _ => mul_le_mul_of_nonneg_left ?_ (h.1 z).le
      have hu : p z ≤ 1 :=
        (single_le_sum (s:=univ) (fun y _ => (h.1 y).le) (mem_univ z)).trans_eq h.2
      refine (Real.log_le_sub_one_of_pos (div_pos (h.1 z) ((base_pos hq).1 z))).trans ?_
      have eq : p z / baseLaw q z = p z * (q:ℝ)^2 := by unfold baseLaw; field_simp
      rw [eq]
      linarith only [mul_le_mul_of_nonneg_right hu (sq_nonneg (q:ℝ))]
    _ = _ := by rw [← sum_mul,h.2,one_mul]

theorem lag_floor (hk : Admissible K) (F : Equiv.Perm (Word n q)) (t : ℕ) (i : Fin n) :
    -((q:ℝ)^2) ≤ lagGap K F t i := by
  haveI : NeZero q := ⟨hk.prime.ne_zero⟩
  have h := iterate_pos (K:=K) (fun a => ⟨hk.positive a,hk.stochastic a⟩) t
  have hp := KL_nonneg (pair_general hk.prime h) (base_pos hk.prime)
  have hu := bound_kl hk.prime (pair_general hk.prime (iterate_pos (projected_pos hk F i) t))
  unfold lagGap
  linarith only [hp,hu]

/-- A proof of the single-row statement gives the full far bound. -/
theorem far_of_single (hk : Admissible K) {a : ℝ} (hn : NearBound K a)
    (h : SingleLag K a) : FarBound K a := by
  obtain ⟨t,c,d,hc,hd,hg⟩ := h
  obtain ⟨C,hC,H⟩ := far_lag_estimate hk hn t (half_pos hc)
  let A := (c+(q:ℝ)^2)/d
  have ha : 0 < A := by unfold A; positivity
  refine ⟨(c/2)/(C+4*A),by positivity,?_⟩
  intro n hpos F j σ best e
  let M := univ.filter (fun i => ¬ e i ≤ a)
  have row (i) (hi : i ∈ M) : c ≤ lagGap K F t i + A * energy K F i := by
    have far (k s) : a < rowErr F i k s :=
      lt_of_lt_of_le (lt_of_not_ge (mem_filter.mp hi).2) (best i k s)
    rcases lt_or_ge (energy K F i) d with h1|h1
    · exact (hg n F i far h1).trans (le_add_of_nonneg_right
        (mul_nonneg ha.le (energy_nonneg _ _ _)))
    · have hu := mul_le_mul_of_nonneg_left h1 ha.le
      rw [show A*d = c+(q:ℝ)^2 from div_mul_cancel₀ _ hd.ne'] at hu
      linarith only [hu,lag_floor hk F t i]
  have sumrows := sum_le_sum row
  rw [sum_const,nsmul_eq_mul,sum_add_distrib,← mul_sum] at sumrows
  have hcost := (sum_le_sum_of_subset_of_nonneg (f:=energy K F) (subset_univ M)
    (fun i _ _ => energy_nonneg _ _ _)).trans (projected_cost hk F)
  have ht : (∑ i ∈ M, lagGap K F t i) ≤ (M.card:ℝ) * (c/2) + C * budget K F :=
    (abs_le.mp (H n hpos F j σ best)).2
  change (c/2)/(C+4*A) * (M.card:ℝ) ≤ budget K F
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity : 0 < C+4*A)]
  linarith only [sumrows,ht,mul_le_mul_of_nonneg_left hcost ha.le]

theorem stable_of_single_lag (hk : Admissible K)
    (h : ∀ a : ℝ, 0 < a → SingleLag K a) : Stable K := by
  obtain ⟨a,ha,ha',hn⟩ := near_bound hk
  exact stable_of_two_bounds hk ha' hn (far_of_single hk hn (h a ha))

end Indicios.Rigidity
end
#print axioms Indicios.Rigidity.projection_orthogonal
#print axioms Indicios.Rigidity.projected_cost
#print axioms Indicios.Rigidity.far_of_single
#print axioms Indicios.Rigidity.stable_of_single_lag

end

section


noncomputable section
namespace Indicios.Rigidity
open Finset
variable {q n : ℕ}
variable {K : Kernel q}
open Filter Topology

structure Row (q : ℕ) where
  length : ℕ
  code : Equiv.Perm (Word length q)
  idx : Fin length

def Row.kernel (r : Row q) (K : Kernel q) := projected K r.code r.idx
def Row.cost (r : Row q) (K : Kernel q) := energy K r.code r.idx
def Row.far (r : Row q) (a : ℝ) := ∀ j σ, a < rowErr r.code r.idx j σ

def LimitRow (K : Kernel q) (a : ℝ) (S : Kernel q) : Prop :=
  ∃ rows : ℕ → Row q, (∀ j, (rows j).far a) ∧
    Tendsto (fun j => (rows j).cost K) atTop (𝓝 0) ∧
    Tendsto (fun j => (rows j).kernel K) atTop (𝓝 S)

def past (K : Kernel q) (t : ℕ) := pairLaw (atLag K t)
def info (K : Kernel q) (t : ℕ) := KL (past K t) (baseLaw q)

theorem compact_rows (hk : Admissible K) (rows : ℕ → Row q) :
    ∃ (S : Kernel q) (f : ℕ → ℕ), StrictMono f ∧
      Tendsto (fun j => (rows (f j)).kernel K) atTop (𝓝 S) := by
  let top : Kernel q := fun _ _ => 1
  have h (i) : (rows i).kernel K ∈ Set.Icc 0 top := by
    have law (a) : PosLaw ((rows i).kernel K a) := projected_pos hk _ _ a
    refine ⟨fun a b => ((law a).1 b).le,fun a b => ?_⟩
    exact (single_le_sum (s:=univ) (fun y _ => ((law a).1 y).le)
      (mem_univ b)).trans_eq (law a).2
  obtain ⟨S,_,f,hf,hh⟩ := isCompact_Icc.tendsto_subseq h
  exact ⟨S,f,hf,hh⟩

theorem power_limit {M : ℕ → Kernel q} {S : Kernel q}
    (h : Tendsto M atTop (𝓝 S)) (t : ℕ) (a b : Letters q) :
    Tendsto (fun j => atLag (M j) t a b) atTop (𝓝 (atLag S t a b)) := by
  induction t generalizing a b with
  | zero => exact tendsto_pi_nhds.mp (tendsto_pi_nhds.mp h a) b
  | succ t ih =>
    simp only [atLag,composeK]
    exact tendsto_finset_sum _ fun c _ => (ih a c).mul
      (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp h c) b)

theorem info_limit (hp : (0:ℝ) < q) {M : ℕ → Kernel q} {S : Kernel q}
    (h : Tendsto M atTop (𝓝 S)) (t : ℕ) (hs : PosLaw (past S t)) :
    Tendsto (fun j => info (M j) t) atTop (𝓝 (info S t)) := by
  unfold info KL
  refine tendsto_finset_sum _ fun z _ => ?_
  have hu : Tendsto (fun j => past (M j) t z) atTop (𝓝 (past S t z)) :=
    (power_limit h t z.1 z.2).div_const _
  have hb : 0 < baseLaw q z := by unfold baseLaw; positivity
  exact hu.mul ((hu.div_const _).log (div_pos (hs.1 z) hb).ne')


/-- Uniform at one fixed lag on limiting kernels implies uniform over
all sufficiently invariant distant rows, regardless of word length. -/
theorem transfer_limit (hk : Admissible K) {a c : ℝ} {t : ℕ} (hc : 0 < c)
    (gap : ∀ S, LimitRow K a S → PosLaw (past S t) ∧ c ≤ info K t - info S t) :
    SingleLag K a := by
  have hp : (0:ℝ) < q := by exact_mod_cast hk.prime.pos
  by_contra h
  have ex (j : ℕ) : ∃ r : Row q, r.far a ∧ r.cost K < 1/((j:ℝ)+1) ∧
      info K t - info (r.kernel K) t < c/2 := by
    by_contra! bad
    refine h ⟨t,c/2,1/((j:ℝ)+1),half_pos hc,by positivity,?_⟩
    intro n F i hi he
    exact bad ⟨n,F,i⟩ hi he
  choose rows hfar he hgap using ex
  obtain ⟨S,f,hf,hlim⟩ := compact_rows hk rows
  have hz : Tendsto (fun j => (rows j).cost K) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (fun _ => energy_nonneg _ _ _)
      (fun j => (he j).le)
  have hr : LimitRow K a S :=
    ⟨rows ∘ f,fun j => hfar (f j),hz.comp hf.tendsto_atTop,hlim⟩
  obtain ⟨hs,hb⟩ := gap S hr
  have hh := le_of_tendsto' ((tendsto_const_nhds (x:=info K t)).sub (info_limit hp hlim t hs))
    (fun j => (hgap (f j)).le)
  linarith only [hh,hb,hc]

end Indicios.Rigidity
end

noncomputable section
namespace Indicios.Rigidity
open Finset
variable {q n : ℕ}
variable {K : Kernel q}
open Filter Topology

abbrev Cell (q : ℕ) := Letters q × Letters q
def sqDist (x y : Cell q → ℝ) := ∑ z, (x z - y z)^2

/-- Finite data required at the first missing eigenvalue. The units are
probabilities of pairs, so the curvature at equilibrium is q^2.
The block label is a pair of representatives of old classes. -/
def Layer (K S : Kernel q) (t : ℕ) (floor : ℝ) : Prop :=
  PosLaw (past S t) ∧
  ∃ (b : Cell q → Cell q) (m : Cell q → ℝ) (z : ℝ) (r : ℕ),
    floor ≤ z ∧
    (∀ w, (∑ x, if b x = w then past K t x else 0) =
      ∑ x, if b x = w then past S t x else 0) ∧
    (∀ x, Curvature ((q:ℝ)^2) (q/8) (m (b x)) (past K t x)) ∧
    (∀ x, Curvature ((q:ℝ)^2) (q/8) (m (b x)) (past S t x)) ∧
    ((r:ℝ)+1)*z ≤ sqDist (past K t) (m ∘ b) ∧
    sqDist (past S t) (m ∘ b) ≤ ((r:ℝ)+1/4)*z ∧
    sqDist (past K t) (m ∘ b) ≤ (q:ℝ)*z ∧
    sqDist (past S t) (m ∘ b) ≤ (q:ℝ)*z

theorem price_of_layer (hk : Admissible K) {S : Kernel q} {t : ℕ} {u : ℝ}
    (_hu : 0 < u) (layer : Layer K S t u) :
    (q:ℝ)^2/8 * u ≤ info K t - info S t := by
  haveI : NeZero q := ⟨hk.prime.ne_zero⟩
  have hq : (0:ℝ) < q := by exact_mod_cast hk.prime.pos
  have hp : PosLaw (past K t) := pair_general hk.prime
    (iterate_pos (K:=K) (fun a => ⟨hk.positive a,hk.stochastic a⟩) t)
  obtain ⟨hs,b,m,z,r,hz,he,h1,h2,h3,h4,h5,h6⟩ := layer
  have h := (abs_le.mp (blockEstimate b (past K t) (past S t) m
    (by positivity : (0:ℝ) ≤ q/8) he h1 h2)).1
  have hd : 3/4*z ≤ sqDist (past K t) (m ∘ b) - sqDist (past S t) (m ∘ b) := by
    linarith only [h3,h4]
  have hb : sqDist (past K t) (m ∘ b) + sqDist (past S t) (m ∘ b) ≤ 2*q*z := by
    linarith only [h5,h6]
  simp only [sqDist,Function.comp_apply] at hd hb
  unfold info baseLaw
  rw [Refresh.kl_diff hp hs (by positivity),sum_sub_distrib]
  linarith only [h,mul_le_mul_of_nonneg_left hd (sq_nonneg (q:ℝ)),
    mul_le_mul_of_nonneg_left hb hq.le,mul_le_mul_of_nonneg_left hz (sq_nonneg (q:ℝ))]

/-- This is the remaining classification statement, not an axiom. -/
def Classification (K : Kernel q) : Prop :=
  ∀ a : ℝ, 0 < a → ∃ (t : ℕ) (u : ℝ), 0 < u ∧
    ∀ S, LimitRow K a S → Layer K S t u

theorem stable_of_classification (hk : Admissible K) (h : Classification K) :
    Stable K := by
  have hp : (0:ℝ) < q := by exact_mod_cast hk.prime.pos
  apply stable_of_single_lag hk
  intro a ha
  obtain ⟨t,u,hu,H⟩ := h a ha
  refine transfer_limit hk (t:=t) (by positivity : 0 < (q:ℝ)^2/8*u) ?_
  exact fun S hS => ⟨(H S hS).1,price_of_layer hk hu (H S hS)⟩

end Indicios.Rigidity
end
#print axioms Indicios.Rigidity.compact_rows
#print axioms Indicios.Rigidity.transfer_limit
#print axioms Indicios.Rigidity.price_of_layer
#print axioms Indicios.Rigidity.stable_of_classification

end

section


noncomputable section
namespace Indicios.Rigidity
open Finset
variable {q n : ℕ}
variable {K : Kernel q}
open Filter Topology

def scale (r : Row q) := (q:ℝ)^r.length

def residual (K : Kernel q) (r : Row q) (v : Letters q → ℝ) (l : ℝ) :=
  defect K (fun x => v (r.code x r.idx)) l / scale r

def discrepancy (M : Kernel q) (v : Letters q → ℝ) (l : ℝ) :=
  ∑ b, (mv M v b - l * v b)^2

theorem observable (hp : (0:ℝ) < q) (K : Kernel q) (r : Row q) (v : Letters q → ℝ)
    (l : ℝ) : residual K r v l ≤
      2 * (∑ b, v b ^ 2) * r.cost K + 2 * (q:ℝ)⁻¹ * discrepancy (r.kernel K) v l := by
  let F := r.code
  let i := r.idx
  let W := ∑ b, v b ^ 2
  let R := r.kernel K
  let X (x) := F x i
  let T := prodK K r.length
  let d (x b) := marg (future K F x) i b - R (X x) b
  have hu (x) : mv T (v ∘ X) x - mv R v (X x) = ∑ b, v b * d x b := by
    have e : (∑ b, marg (future K F x) i b * v b) = mv T (v ∘ X) x := by
      unfold marg
      rw [push_expect,← Equiv.sum_comp F]
      simp [future,mv,T,X]
    rw [← e,mv,← sum_sub_distrib]
    exact sum_congr rfl fun b _ => by unfold d; ring
  have step (x) : (mv T (v ∘ X) x - l * v (X x))^2 ≤
      2*W*(∑ b, d x b ^ 2) + 2*(mv R v (X x) - l*v (X x))^2 := by
    have h := sum_mul_sq_le_sq_mul_sq univ v (d x)
    rw [← hu] at h
    unfold W
    linarith only [h,sq_nonneg (mv T (v ∘ X) x - 2*mv R v (X x) + l*v (X x))]
  have h := sum_le_sum (s:=univ) fun x _ => step x
  rw [sum_add_distrib,← mul_sum,← mul_sum] at h
  have hz : (∑ x, (mv R v (X x) - l*v (X x))^2) =
      scale r * (q:ℝ)⁻¹ * discrepancy R v l :=
    balanced hp F i (fun b => (mv R v b - l*v b)^2)
  rw [hz] at h
  have hn : 0 < scale r := by unfold scale; positivity
  rw [residual,div_le_iff₀ hn]
  refine le_trans h (le_of_eq ?_)
  change 2*W * errEnergy K F i R + 2*(scale r * (q:ℝ)⁻¹ * discrepancy R v l) =
    (2*W * (errEnergy K F i R / scale r) + 2*(q:ℝ)⁻¹ * discrepancy R v l)*scale r
  field_simp
  ring

theorem limit_residual (hp : (0:ℝ) < q) {rows : ℕ → Row q} {S : Kernel q}
    (he : Tendsto (fun j => (rows j).cost K) atTop (𝓝 0))
    (hs : Tendsto (fun j => (rows j).kernel K) atTop (𝓝 S))
    {v : Letters q → ℝ} {l : ℝ} (hv : ∀ a, mv S v a = l * v a) :
    Tendsto (fun j => residual K (rows j) v l) atTop (𝓝 0) := by
  have ht (a) : Tendsto (fun j => mv ((rows j).kernel K) v a) atTop (𝓝 (l * v a)) := by
    rw [← hv]
    exact tendsto_finset_sum _ fun b _ =>
      (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hs a) b).mul_const (v b)
  have hd : Tendsto (fun j => discrepancy ((rows j).kernel K) v l) atTop (𝓝 0) := by
    have hg (a) : Tendsto (fun j => (mv ((rows j).kernel K) v a - l*v a)^2) atTop (𝓝 0) := by
      simpa using ((ht a).sub_const (l*v a)).pow 2
    simpa [discrepancy] using tendsto_finset_sum univ (fun a _ => hg a)
  have hu := (he.const_mul (2*(∑ b, v b ^ 2))).add (hd.const_mul (2*(q:ℝ)⁻¹))
  rw [mul_zero,mul_zero,add_zero] at hu
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
    (fun j => div_nonneg (defect_nonneg _ _ _) (by unfold scale; positivity))
    (fun j => observable hp K (rows j) v l)


def tableError (r : Row q) (v : Letters q → ℝ) {k : ℕ}
    (e : Fin k ↪ Fin r.length) (h : Word k q → Letters q) :=
  mismatch (fun x => v (r.code x r.idx)) ((v ∘ h) ∘ pick e) / scale r

/-- Every fixed nonzero limiting eigenmode has exact uniformly bounded
representatives. The thresholds work for the entire tail of the sequence. -/
theorem limiting_tables (hk : Admissible K) {rows : ℕ → Row q} {S : Kernel q}
    (he : Tendsto (fun j => (rows j).cost K) atTop (𝓝 0))
    (hs : Tendsto (fun j => (rows j).kernel K) atTop (𝓝 S))
    {v : Letters q → ℝ} {l : ℝ} (hl : l ≠ 0)
    (hb : ∀ a, |v a| ≤ 1/2) (hv : ∀ a, mv S v a = l * v a) :
    ∃ D : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
      ∃ (k : ℕ) (e : Fin k ↪ Fin (rows j).length) (h : Word k q → Letters q),
        k ≤ D ∧ (∀ x, mv (prodK K k) (v ∘ h) x = l * v (h x)) ∧
        tableError (rows j) v e h < ε := by
  haveI : NeZero q := ⟨hk.prime.ne_zero⟩
  have hp : (0:ℝ) < q := by exact_mod_cast hk.prime.pos
  obtain ⟨D,d,C,hd,hc,H⟩ := finite_value_eigenfunction hk v hb hl
  have hz := limit_residual hp he hs hv
  refine ⟨D,?_⟩
  intro ε hε
  have h1 := hz.eventually (gt_mem_nhds hd)
  have h2 := hz.eventually (gt_mem_nhds (div_pos hε hc))
  filter_upwards [h1,h2] with j h1' h2'
  have hn : 0 < scale (rows j) := by unfold scale; positivity
  have hx : residual K (rows j) v l < d := h1'
  have hy : residual K (rows j) v l < ε/C := h2'
  obtain ⟨k,e,h,hk',heq,hm⟩ := H (rows j).length
    (fun x => (rows j).code x (rows j).idx) ((div_lt_iff₀ hn).mp hx)
  refine ⟨k,e,h,hk',heq,?_⟩
  unfold tableError
  refine (div_le_div_of_nonneg_right hm hn.le).trans_lt ?_
  rw [mul_div_assoc,mul_comm]
  exact (lt_div_iff₀ hc).mp hy

end Indicios.Rigidity
end
#print axioms Indicios.Rigidity.observable
#print axioms Indicios.Rigidity.limit_residual
#print axioms Indicios.Rigidity.limiting_tables

end

section


noncomputable section
namespace Indicios.Rigidity
open Finset
variable {q n : ℕ}
variable {K : Kernel q}
open Filter Topology

def basisWord (D : Frame K) (s x : Word n q) := ∏ i, D.vec (s i) (x i)
def eigenWord (D : Frame K) (s : Word n q) := ∏ i, D.val (s i)
def coeff (D : Frame K) (f : Word n q → ℝ) (s : Word n q) :=
  ∑ x, basisWord D s x * f x

theorem product_resolution (D : Frame K) (x y : Word n q) :
    (∑ s, basisWord D s x * basisWord D s y) = if x=y then 1 else 0 := by
  simp only [basisWord,← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i b => D.vec b (x i) * D.vec b (y i))]
  simp only [D.resolve,prod_boole,mem_univ,true_implies]
  by_cases h : x = y
  · simp [h]
  · rw [if_neg (mt funext h),if_neg h]

theorem inversion (D : Frame K) (f : Word n q → ℝ) (x : Word n q) :
    (∑ s, basisWord D s x * coeff D f s) = f x := by
  simp only [coeff,mul_sum,← mul_assoc]
  rw [sum_comm]
  simp [← sum_mul,product_resolution,ite_mul]

theorem product_eigen (D : Frame K) (s y : Word n q) :
    (∑ x, basisWord D s x * prodK K n x y) = eigenWord D s * basisWord D s y := by
  simp only [basisWord,prodK,← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i b => D.vec (s i) b * K b (y i))]
  simp only [D.eig,prod_mul_distrib,eigenWord]

theorem proper_mode (D : Frame K) {f : Word n q → ℝ} {l : ℝ}
    (he : ∀ x, mv (prodK K n) f x = l * f x)
    (s : Word n q) (hs : coeff D f s ≠ 0) : l = eigenWord D s := by
  apply mul_right_cancel₀ hs
  calc
    _ = ∑ x, basisWord D s x * mv (prodK K n) f x := by
      simp only [he,coeff,mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    _ = _ := by
      simp only [mv,coeff,mul_sum,← mul_assoc]
      rw [sum_comm]
      refine sum_congr rfl fun y _ => ?_
      rw [← sum_mul,product_eigen]

theorem locate_product (D : Frame K) {f : Word n q → ℝ} {l : ℝ}
    (he : ∀ x, mv (prodK K n) f x = l * f x) (hf : ∃ x, f x ≠ 0) :
    ∃ s : Word n q, l = eigenWord D s := by
  obtain ⟨x,hx⟩ := hf
  by_contra! h
  apply hx
  rw [← inversion D f x]
  refine sum_eq_zero fun s _ => mul_eq_zero_of_right _ ?_
  exact not_ne_iff.mp (fun b => h s (proper_mode D he s b))

/-- The event on which a nonzero symbol label occurs has mass at least
1/q, so an accurate table cannot be the zero eigenfunction. -/
theorem table_nonzero (hp : (0:ℝ) < q) (r : Row q) {v : Letters q → ℝ}
    (hv : ∃ a, v a ≠ 0) {k : ℕ} {e : Fin k ↪ Fin r.length}
    {h : Word k q → Letters q} (hm : tableError r v e h < (q:ℝ)⁻¹) :
    ∃ x, (v ∘ h) x ≠ 0 := by
  obtain ⟨a,ha⟩ := hv
  by_contra! hz
  have hn : 0 < scale r := by unfold scale; positivity
  rw [tableError,div_lt_iff₀ hn,mul_comm] at hm
  have ht := balanced hp r.code r.idx (fun b => if b=a then 1 else 0)
  simp only [sum_ite_eq',mem_univ,if_true,mul_one] at ht
  apply (not_le_of_gt hm)
  unfold scale
  rw [← ht]
  refine sum_le_sum fun x _ => ?_
  by_cases he : r.code x r.idx = a
  · rw [if_pos he,if_pos]
    change v (r.code x r.idx) ≠ (v ∘ h) (pick e x)
    rw [he]
    exact fun h' => ha (h'.trans (hz (pick e x)))
  · rw [if_neg he]
    split <;> norm_num

theorem spectrum_of_limit (D : Frame K) (hk : Admissible K) {a : ℝ} {S : Kernel q}
    (hs : LimitRow K a S) {v : Letters q → ℝ} {l : ℝ} (hl : l ≠ 0)
    (hn : ∃ b, v b ≠ 0) (hb : ∀ b, |v b| ≤ 1/2)
    (hv : ∀ b, mv S v b = l * v b) :
    ∃ k : ℕ, ∃ s : Word k q, l = eigenWord D s := by
  have hp : (0:ℝ) < q := by exact_mod_cast hk.prime.pos
  obtain ⟨rows,_,he,h⟩ := hs
  obtain ⟨_,H⟩ := limiting_tables hk he h hl hb hv
  obtain ⟨j,k,e,g,_,hg,hg'⟩ := (H _ (inv_pos.mpr hp)).exists
  exact ⟨k,locate_product D hg (table_nonzero hp (rows j) hn hg')⟩


/-- A single finite set covers the spectrum above a positive threshold
in every dimension, including all limiting row kernels. -/
theorem finite_products (D : Frame K) {ρ k : ℝ} (hr : 0 < ρ) (hr' : ρ < 1)
    (bound : ∀ s, D.val s ≠ 1 → D.val s ≤ ρ) (hk : 0 < k) :
    ∃ E : Finset ℝ, ∀ m : ℕ, ∀ s : Word m q, k ≤ eigenWord D s → eigenWord D s ∈ E := by
  classical
  obtain ⟨d,hd⟩ := exists_pow_lt_of_lt_one hk hr'
  let I := Σ i : Fin (d+1), Word i.val q
  let p : I → ℝ := fun z => eigenWord D z.2
  refine ⟨univ.image p,?_⟩
  intro m s hs
  let J := univ.filter fun i => D.val (s i) ≠ 1
  have eq : (∏ i ∈ J, D.val (s i)) = eigenWord D s := by
    refine prod_subset (subset_univ J) ?_
    intro i hi hj
    exact not_ne_iff.mp fun h => hj (mem_filter.mpr ⟨hi,h⟩)
  have hcard : J.card < d := by
    apply lt_of_not_ge
    intro he
    have hu : (∏ i ∈ J, D.val (s i)) ≤ ∏ _i ∈ J, ρ :=
      prod_le_prod (fun _ _ => (D.pos _).le) (fun i hi => bound _ (mem_filter.mp hi).2)
    rw [eq,prod_const] at hu
    exact (not_lt_of_ge (hs.trans (hu.trans (pow_le_pow_of_le_one hr.le hr'.le he)))) hd
  let w : Word J.card q := fun j => s (J.equivFin.symm j).val
  refine mem_image.mpr ⟨⟨⟨J.card,by omega⟩,w⟩,mem_univ _,?_⟩
  change eigenWord D w = _
  rw [← eq,← prod_attach]
  exact J.equivFin.symm.prod_comp (fun i => D.val (s i.val))

theorem uniform_spectrum (D : Frame K) (h : Admissible K)
    {ρ k : ℝ} (hr : 0 < ρ) (hr' : ρ < 1)
    (bound : ∀ s, D.val s ≠ 1 → D.val s ≤ ρ) (hk : 0 < k) :
    ∃ E : Finset ℝ, ∀ (a : ℝ) (S : Kernel q), LimitRow K a S →
      ∀ (l : ℝ) (v : Letters q → ℝ), k ≤ l → (∃ b, v b ≠ 0) →
      (∀ b, |v b| ≤ 1/2) → (∀ b, mv S v b = l * v b) → l ∈ E := by
  obtain ⟨E,H⟩ := finite_products D hr hr' bound hk
  refine ⟨E,?_⟩
  intro a S hs l v hl hn hb hv
  obtain ⟨j,s,e⟩ := spectrum_of_limit D h hs (hk.trans_le hl).ne' hn hb hv
  rw [e] at hl ⊢
  exact H j s hl

end Indicios.Rigidity
end
#print axioms Indicios.Rigidity.inversion
#print axioms Indicios.Rigidity.locate_product
#print axioms Indicios.Rigidity.spectrum_of_limit
#print axioms Indicios.Rigidity.finite_products
#print axioms Indicios.Rigidity.uniform_spectrum

end

section


noncomputable section
namespace Indicios.Rigidity
open Finset
variable {q n : ℕ}
variable {K : Kernel q}
open Filter Topology

/-- Raw uniform bounds at the first spectral layer of smaller dimension.
R simultaneously bounds the nontrivial spectral radius and the relative
size of modes strictly below the missing level. -/
def Cut (K S : Kernel q) (k R : ℝ) : Prop :=
  ∃ (β : ℝ) (r : ℕ) (b : Cell q → Cell q) (m : ℕ → Cell q → ℝ),
    k ≤ β ∧ ∀ t : ℕ,
      let z := (β^(t+1)/(q:ℝ))^2
      let x := past K t
      let y := past S t
      let u := m t ∘ b
      (∑ w, y w) = 1 ∧
      (∀ w, (∑ i, if b i = w then x i else 0) = ∑ i, if b i = w then y i else 0) ∧
      (∀ i, |(q:ℝ)^2*u i - 1| ≤ q * R^(t+1)) ∧
      (∀ i, |(q:ℝ)^2*x i - 1| ≤ q * R^(t+1)) ∧
      (∀ i, |(q:ℝ)^2*y i - 1| ≤ q * R^(t+1)) ∧
      ((r:ℝ)+1)*z ≤ sqDist x u ∧
      sqDist y u ≤ ((r:ℝ)+q*R^(t+1))*z ∧
      sqDist x u ≤ q*z ∧ sqDist y u ≤ q*z

def MissingLayer (K : Kernel q) : Prop :=
  ∃ k R : ℝ, 0 < k ∧ 0 < R ∧ R < 1 ∧
    ∀ (a : ℝ), 0 < a → ∀ S, LimitRow K a S → Cut K S k R

theorem curvature_at_lag {Q x y d : ℝ} (hp : 1 ≤ Q)
    (hd : Q * d ≤ 1/32) (hx : |Q^2*x-1| ≤ d) (hy : |Q^2*y-1| ≤ d) :
    Curvature (Q^2) (Q/8) x y := by
  intro z hz
  have hq : 0 < Q := by linarith
  have h0 : 0 ≤ d := (abs_nonneg _).trans hx
  have hc : d ≤ 1/32 := (le_mul_of_one_le_left h0 hp).trans hd
  rw [abs_le] at hx hy
  have hu : -d ≤ Q^2*z-1 ∧ Q^2*z-1 ≤ d := by
    rcases Set.mem_uIcc.mp hz with h|h <;>
      constructor <;> linarith only [hx.1,hx.2,hy.1,hy.2,
        mul_le_mul_of_nonneg_left h.1 (sq_nonneg Q),mul_le_mul_of_nonneg_left h.2 (sq_nonneg Q)]
  have hz' : 0 < z := pos_of_mul_pos_right (by linarith only [hu.1,hc] : 0 < Q^2*z)
    (sq_nonneg _)
  have h : d ≤ Q*z/8 := by
    apply le_of_mul_le_mul_left _ hq
    linarith only [hu.1,hd,hc]
  refine ⟨hz',?_⟩
  rw [abs_le]
  constructor <;> apply le_of_mul_le_mul_right _ hz' <;>
    rw [sub_mul,inv_mul_cancel₀ hz'.ne'] <;> linarith only [h,hu.1,hu.2]

theorem classification_of_missing (hk : Admissible K) (h : MissingLayer K) :
    Classification K := by
  obtain ⟨k,R,hk',hr,hr',H⟩ := h
  have hp : (0:ℝ) < q := by exact_mod_cast hk.prime.pos
  have hq : (1:ℝ) ≤ q := by exact_mod_cast hk.prime.pos
  obtain ⟨t,ht⟩ := exists_pow_lt_of_lt_one
    (show (0:ℝ) < (1/32)/(q:ℝ)^2 by positivity) hr'
  have hs : R^(t+1) ≤ (1/32)/(q:ℝ)^2 := by
    rw [pow_succ]
    exact (mul_le_of_le_one_right (by positivity) hr'.le).trans ht.le
  let d := (q:ℝ) * R^(t+1)
  have hd : (q:ℝ)*d ≤ 1/32 := by
    unfold d
    rw [← mul_assoc,← sq,mul_comm]
    exact (le_div_iff₀ (by positivity : (0:ℝ) < (q:ℝ)^2)).mp hs
  have hd' : d ≤ 1/4 := by
    have h1 := le_mul_of_one_le_left (by unfold d; positivity : 0 ≤ d) hq
    linarith
  intro a ha
  refine ⟨t,(k^(t+1)/(q:ℝ))^2,by positivity,?_⟩
  intro S hS
  obtain ⟨β,r,b,m,hβ,cut⟩ := H a ha S hS
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := cut t
  have curv (i) := curvature_at_lag hq hd (h3 i) (h5 i)
  refine ⟨⟨fun i => (curv i _ Set.right_mem_uIcc).1,h1⟩, b,m t,(β^(t+1)/(q:ℝ))^2,r,
    ?_,h2,fun i => curvature_at_lag hq hd (h3 i) (h4 i),curv,h6,?_,h8,h9⟩
  · exact pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ hk'.le hβ _) hp.le) _
  · exact h7.trans (mul_le_mul_of_nonneg_right (add_le_add (le_refl _) hd') (sq_nonneg _))

theorem stable_of_missing (hk : Admissible K) (h : MissingLayer K) : Stable K :=
  stable_of_classification hk (classification_of_missing hk h)

end Indicios.Rigidity
end
#print axioms Indicios.Rigidity.curvature_at_lag
#print axioms Indicios.Rigidity.classification_of_missing
#print axioms Indicios.Rigidity.stable_of_missing

end

section


noncomputable section
namespace Indicios.Rigidity
open Finset
variable {q n : ℕ}
variable {K : Kernel q}
open Filter Topology

variable {V : Type} [DecidableEq V]

def count {A : Type} [Fintype A] (f : A → V) (c : V) : ℕ :=
  ∑ x, if f x = c then 1 else (0:ℕ)

def vectorError (r : Row q) (u : Letters q → V) {k : ℕ}
    (e : Fin k ↪ Fin r.length) (h : Word k q → V) : ℝ :=
  (∑ x, if h (pick e x) = u (r.code x r.idx) then (0:ℝ) else 1) / scale r

theorem close_counts {a b : ℕ} (h : |(a:ℝ)-b| < 1) : a = b := by
  rw [abs_lt] at h
  have h1 : a < b+1 := by exact_mod_cast (show (a:ℝ)<b+1 by linarith)
  have h2 : b < a+1 := by exact_mod_cast (show (b:ℝ)<a+1 by linarith)
  omega

/-- The label may be the entire tuple of old and new modes. No
independence assumption between the input list and the output is used. -/
theorem joint_counts (hp : (0:ℝ) < q) (r : Row q) (u : Letters q → V)
    {k : ℕ} (e : Fin k ↪ Fin r.length) (h : Word k q → V)
    (he : vectorError r u e h < 1/((q:ℝ)*(q:ℝ)^k)) (c : V) :
    q * count h c = q^k * count u c := by
  let f (b : V) : ℝ := if b=c then 1 else 0
  have hn : 0 < scale r := by unfold scale; positivity
  have e1 : (∑ x, f (h (pick e x))) / scale r = (count h c:ℝ)/(q:ℝ)^k := by
    have hh := uniform_pick hp e (f ∘ h)
    simpa only [count,Nat.cast_sum,Nat.cast_ite,Nat.cast_zero,Nat.cast_one,f,
      Function.comp_apply,scale] using hh
  have e2 : (∑ x, f (u (r.code x r.idx))) / scale r = (count u c:ℝ)/(q:ℝ) := by
    change (∑ x, (f ∘ u) (r.code x r.idx)) / scale r = _
    rw [balanced hp r.code r.idx (f ∘ u)]
    have hu : (∑ a, (f ∘ u) a) = (count u c:ℝ) := by
      simp [count,f]
    rw [hu]
    unfold scale
    field_simp
    ring
  have bound : |(count h c:ℝ)/(q:ℝ)^k - (count u c:ℝ)/(q:ℝ)| ≤ vectorError r u e h := by
    rw [← e1,← e2,← sub_div,abs_div,abs_of_pos hn,← sum_sub_distrib]
    refine div_le_div_of_nonneg_right ((abs_sum_le_sum_abs _ _).trans ?_) hn.le
    refine sum_le_sum fun x _ => ?_
    by_cases ha : h (pick e x) = u (r.code x r.idx)
    · simp [ha]
    · rw [if_neg ha]
      unfold f
      split <;> split <;> norm_num
  have small := bound.trans_lt he
  rw [div_sub_div _ _ (by positivity) hp.ne',abs_div,
    abs_of_pos (by positivity : 0 < (q:ℝ)^k*q),mul_comm (q:ℝ) ((q:ℝ)^k),
    div_lt_div_iff_of_pos_right (by positivity)] at small
  apply close_counts
  simpa only [Nat.cast_mul,Nat.cast_pow,mul_comm] using small

/-- Match all components at once by pairing equal-value fibers. -/
theorem align {u v : Letters q → V} (h : ∀ c, count u c = count v c) :
    ∃ σ : Equiv.Perm (Letters q), ∀ a, u a = v (σ a) := by
  classical
  have card (c : V) :
      Fintype.card {a // u a = c} = Fintype.card {a // v a = c} := by
    simpa only [count,sum_boole,Nat.cast_id,Fintype.card_subtype] using h c
  let f (c) := Fintype.equivOfCardEq (card c)
  let σ := (Equiv.sigmaFiberEquiv u).symm.trans
    ((Equiv.sigmaCongrRight f).trans (Equiv.sigmaFiberEquiv v))
  refine ⟨σ,fun a => ?_⟩
  exact (f (u a) ⟨a,rfl⟩).property.symm

end Indicios.Rigidity
end
#print axioms Indicios.Rigidity.joint_counts
#print axioms Indicios.Rigidity.align

end

section


noncomputable section
namespace Indicios.Rigidity
open Finset
variable {q n : ℕ}
variable {K : Kernel q}
open Filter Topology

/-- In contrast to the stronger fixed-label criterion MissingLayer,
this condition allows the output labels to be aligned separately at each limit. -/
def FirstDeficit (K : Kernel q) : Prop :=
  ∃ k R : ℝ, 0 < k ∧ 0 < R ∧ R < 1 ∧
    ∀ a : ℝ, 0 < a → ∀ S, LimitRow K a S →
      ∃ σ : Equiv.Perm (Letters q), Cut K (renamed S σ) k R

theorem rename_power (S : Kernel q) (σ : Equiv.Perm (Letters q)) (t : ℕ) :
    atLag (renamed S σ) t = renamed (atLag S t) σ := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [atLag,ih]
    funext x y
    exact σ.symm.sum_comp (fun b => atLag S t (σ.symm x) b * S b (σ.symm y))

theorem rename_past (S : Kernel q) (σ : Equiv.Perm (Letters q)) (t : ℕ) :
    past (renamed S σ) t = past S t ∘ pairPerm σ.symm := by
  unfold past
  rw [rename_power]
  rfl

theorem rename_info (S : Kernel q) (σ : Equiv.Perm (Letters q)) (t : ℕ) :
    info (renamed S σ) t = info S t := by
  unfold info
  rw [rename_past]
  exact Equiv.sum_comp (pairPerm σ.symm) (fun x => past S t x *
    Real.log (past S t x / baseLaw q x))

theorem rename_positive {S : Kernel q} {σ : Equiv.Perm (Letters q)} {t : ℕ}
    (h : PosLaw (past (renamed S σ) t)) : PosLaw (past S t) := by
  rw [rename_past] at h
  let e := pairPerm σ.symm
  refine ⟨fun z => ?_,?_⟩
  · have hi : 0 < past S t (e (e.symm z)) := h.1 (e.symm z)
    rwa [Equiv.apply_symm_apply] at hi
  · exact (Equiv.sum_comp e (past S t)).symm.trans h.2

theorem aligned_layers (hk : Admissible K) (h : FirstDeficit K) :
    ∀ a : ℝ, 0 < a → ∃ (t : ℕ) (u : ℝ), 0 < u ∧ ∀ S, LimitRow K a S →
      ∃ σ : Equiv.Perm (Letters q), Layer K (renamed S σ) t u := by
  obtain ⟨k,R,hk',hr,hr',H⟩ := h
  have hp : (0:ℝ) < q := by exact_mod_cast hk.prime.pos
  have hq : (1:ℝ) ≤ q := by exact_mod_cast hk.prime.pos
  obtain ⟨t,ht⟩ := exists_pow_lt_of_lt_one
    (show (0:ℝ) < (1/32)/(q:ℝ)^2 by positivity) hr'
  have hs : R^(t+1) ≤ (1/32)/(q:ℝ)^2 := by
    rw [pow_succ]
    exact (mul_le_of_le_one_right (by positivity) hr'.le).trans ht.le
  let d := (q:ℝ) * R^(t+1)
  have hd : (q:ℝ)*d ≤ 1/32 := by
    unfold d
    rw [← mul_assoc,← sq,mul_comm]
    exact (le_div_iff₀ (by positivity : (0:ℝ) < (q:ℝ)^2)).mp hs
  have hd' : d ≤ 1/4 := by
    have h1 := le_mul_of_one_le_left (by unfold d; positivity : 0 ≤ d) hq
    linarith
  intro a ha
  refine ⟨t,(k^(t+1)/(q:ℝ))^2,by positivity,?_⟩
  intro S hS
  obtain ⟨σ,β,r,b,m,hβ,cut⟩ := H a ha S hS
  refine ⟨σ,?_⟩
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := cut t
  have curv (i) := curvature_at_lag hq hd (h3 i) (h5 i)
  refine ⟨⟨fun i => (curv i _ Set.right_mem_uIcc).1,h1⟩, b,m t,(β^(t+1)/(q:ℝ))^2,r,
    ?_,h2,fun i => curvature_at_lag hq hd (h3 i) (h4 i),curv,h6,?_,h8,h9⟩
  · exact pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ hk'.le hβ _) hp.le) _
  · exact h7.trans (mul_le_mul_of_nonneg_right (add_le_add (le_refl _) hd') (sq_nonneg _))

/-- The general implication used in Paper I, with arbitrary initial output labels. -/
theorem stable_of_first_deficit (hk : Admissible K) (h : FirstDeficit K) : Stable K := by
  have hp : (0:ℝ) < q := by exact_mod_cast hk.prime.pos
  apply stable_of_single_lag hk
  intro a ha
  obtain ⟨t,u,hu,H⟩ := aligned_layers hk h a ha
  refine transfer_limit hk (t:=t) (by positivity : 0 < (q:ℝ)^2/8*u) ?_
  intro S hs
  obtain ⟨σ,hh⟩ := H S hs
  have hg := price_of_layer hk hu hh
  rw [rename_info] at hg
  exact ⟨rename_positive hh.1,hg⟩

end Indicios.Rigidity
end
#print axioms Indicios.Rigidity.rename_power
#print axioms Indicios.Rigidity.rename_info
#print axioms Indicios.Rigidity.aligned_layers
#print axioms Indicios.Rigidity.stable_of_first_deficit

end

section



noncomputable section
namespace Indicios.Rigidity
open Finset Filter Topology
variable {q n : ℕ} {K S : Kernel q} {a : ℝ}

/-- A real resolution, also available when the limit has a zero eigenvalue. -/
structure Diagonal (K : Kernel q) where
  val : Letters q → ℝ
  vec : Letters q → Letters q → ℝ
  eig : ∀ s b, mv K (vec s) b = val s * vec s b
  resolve : ∀ a b, (∑ s, vec s a * vec s b) = if a=b then 1 else 0
  ortho : ∀ s t, (∑ i, vec s i * vec t i) = if s=t then 1 else 0

theorem diagonal_exists (hs : ∀ i j, K i j = K j i) : Nonempty (Diagonal K) := by
  let A : Matrix (Letters q) (Letters q) ℝ := Matrix.of K
  have h : A.IsHermitian := by
    ext i j
    simp only [A, Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial]
    exact hs j i
  let U := h.eigenvectorUnitary
  let V : Matrix (Letters q) (Letters q) ℝ := U
  refine ⟨h.eigenvalues,fun s i => V i s,?_,?_,?_⟩
  · intro s b
    simpa only [V,U,Matrix.IsHermitian.eigenvectorUnitary_apply, Pi.smul_apply,
      smul_eq_mul] using congrFun (h.mulVec_eigenvectorBasis s) b
  · intro i j
    have h1 : V * star V = 1 := U.2.2
    simpa only [Matrix.mul_apply,Matrix.star_apply,star_trivial,Matrix.one_apply]
      using congrFun (congrFun h1 i) j
  · intro i j
    have h1 : star V * V = 1 := U.2.1
    simpa only [Matrix.mul_apply,Matrix.star_apply,star_trivial,Matrix.one_apply]
      using congrFun (congrFun h1 i) j


namespace Diagonal
variable (D : Diagonal K)

theorem unit (s : Letters q) : ∑ b, D.vec s b ^ 2 = 1 := by
  simpa only [sq,if_true] using D.ortho s s

theorem nonzero (s : Letters q) : ∃ b, D.vec s b ≠ 0 := by
  by_contra! hh
  simpa [hh] using D.unit s

theorem bounded (s b : Letters q) : |D.vec s b| ≤ 1 := by
  have hu := (single_le_sum (s:=univ) (f:=fun i => D.vec s i ^ 2)
    (fun i _ => sq_nonneg _) (mem_univ b)).trans_eq (D.unit s)
  exact abs_le.mpr ⟨by nlinarith,by nlinarith⟩

theorem positive (hk : Admissible K) (s : Letters q) : 0 < D.val s := by
  have hh := hk.definite _ (D.nonzero s)
  have eq (i) : (∑ j, D.vec s i * K i j * D.vec s j) = D.val s * (D.vec s i)^2 := by
    simp_rw [mul_assoc]
    rw [← mul_sum]
    change D.vec s i * mv K (D.vec s) i = _
    rw [D.eig]
    ring
  simp_rw [eq,← mul_sum,D.unit,mul_one] at hh
  exact hh

def frame (hk : Admissible K) : Frame K where
  val := D.val
  vec := D.vec
  pos := D.positive hk
  eig := by
    intro s b
    refine Eq.trans ?_ (D.eig s b)
    exact sum_congr rfl fun i _ => by rw [hk.symm i b, mul_comm]
  resolve := D.resolve

theorem small (s b : Letters q) : |D.vec s b / 2| ≤ 1 / 2 := by
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact div_le_div_of_nonneg_right (D.bounded s b) (by norm_num)

theorem half_eigen (s b : Letters q) :
    mv K (fun j => D.vec s j / 2) b = D.val s * (D.vec s b / 2) := by
  simp only [mv,← mul_div_assoc,← sum_div]
  exact congrArg (fun z : ℝ => z / 2) (D.eig s b)

theorem half_nz (s : Letters q) : ∃ b, D.vec s b / 2 ≠ 0 := by
  obtain ⟨b,hb⟩ := D.nonzero s
  exact ⟨b,div_ne_zero hb (by norm_num)⟩
end Diagonal

theorem frame_exists (hk : Admissible K) : Nonempty (Frame K) := by
  obtain ⟨D⟩ := diagonal_exists hk.symm
  exact ⟨D.frame hk⟩

theorem project_symm (hk : Admissible K) (r : Row q) (i j : Letters q) :
    r.kernel K i j = r.kernel K j i := by
  have e (u v : Letters q) := pair_test K r.code r.idx
    (fun z => if z=(u,v) then 1 else 0)
  simp only [mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,if_true] at e
  unfold Row.kernel projected
  rw [e,e j i]
  congr 2
  rw [sum_comm]
  refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
  have hh : prodK K r.length x y = prodK K r.length y x :=
    prod_congr rfl fun _ _ => hk.symm _ _
  simp [hh, and_comm]

structure Regular (S : Kernel q) : Prop where
  symm : ∀ i j, S i j = S j i
  prob : ∀ i, (∀ j, 0 ≤ S i j) ∧ (∑ j, S i j) = 1

theorem regular_limit (hk : Admissible K) (hs : LimitRow K a S) : Regular S := by
  obtain ⟨r,_,_,h⟩ := hs
  have ht (i j : Letters q) : Tendsto (fun m => (r m).kernel K i j) atTop (𝓝 (S i j)) := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp h i) j
  have hp (m i) : PosLaw ((r m).kernel K i) := projected_pos hk _ _ i
  constructor
  · exact fun i j => tendsto_nhds_unique (ht i j)
      ((ht j i).congr' (Eventually.of_forall fun m => project_symm hk (r m) j i))
  · intro i
    refine ⟨fun j => ge_of_tendsto (ht i j)
      (Eventually.of_forall fun m => ((hp m i).1 j).le),?_⟩
    exact tendsto_nhds_unique (tendsto_finset_sum _ fun j _ => ht i j)
      (tendsto_const_nhds.congr' (Eventually.of_forall fun m => (hp m i).2.symm))

theorem regular_base (hk : Admissible K) : Regular K :=
  ⟨hk.symm,fun i => ⟨fun j => (hk.positive i j).le,hk.stochastic i⟩⟩

namespace Diagonal
variable (D : Diagonal K)

theorem invert (f : Letters q → ℝ) (x : Letters q) :
    (∑ s, D.vec s x * (∑ i, D.vec s i * f i)) = f x := by
  simp only [mul_sum,← mul_assoc]
  rw [sum_comm]
  simp_rw [← sum_mul,D.resolve]
  simp [ite_mul]

theorem lag_eigen (s : Letters q) (t : ℕ) (i : Letters q) :
    mv (atLag K t) (D.vec s) i = D.val s^(t+1) * D.vec s i := by
  induction t with
  | zero => simpa only [atLag,zero_add,pow_one] using D.eig s i
  | succ t ih =>
    rw [atLag,mv]
    unfold composeK
    simp only [sum_mul,mul_assoc]
    rw [sum_comm]
    have e (j) : (∑ b, K j b * D.vec s b) = D.val s * D.vec s j := D.eig _ _
    simp_rw [← mul_sum,e, mul_left_comm (atLag K t i _) (D.val s),← mul_sum]
    change D.val s * mv (atLag K t) (D.vec s) i = _
    rw [ih,pow_succ (D.val s) (t+1)]
    ring

theorem expand (t : ℕ) (i j : Letters q) :
    atLag K t i j = ∑ s, D.val s^(t+1) * D.vec s i * D.vec s j := by
  rw [← D.invert (atLag K t i) j]
  refine sum_congr rfl fun s _ => ?_
  rw [← D.lag_eigen,mul_comm]
  congr 1
  exact sum_congr rfl fun k _ => mul_comm _ _

include D in
theorem lag_symm (t : ℕ) (i j : Letters q) :
    atLag K t i j = atLag K t j i := by
  rw [D.expand,D.expand t j]
  exact sum_congr rfl fun _ _ => by ring

end Diagonal

end Indicios.Rigidity
end
#print axioms Indicios.Rigidity.diagonal_exists
#print axioms Indicios.Rigidity.frame_exists
#print axioms Indicios.Rigidity.regular_limit
#print axioms Indicios.Rigidity.Diagonal.expand
#print axioms Indicios.Rigidity.Diagonal.lag_eigen

end

section

noncomputable section
namespace Indicios.Rigidity
open Finset Filter Topology
variable {q n : ℕ} {K S : Kernel q} {a : ℝ}

theorem flat_mode (hk : Admissible K) (hs : LimitRow K a S)
    {l : ℝ} (hl : 1 ≤ l) {v : Letters q → ℝ} (hb : ∀ i, |v i| ≤ 1/2)
    (he : ∀ i, mv S v i = l * v i) : Flat v := by
  haveI : NeZero q := ⟨hk.prime.ne_zero⟩
  have hp : (0:ℝ) < q := by exact_mod_cast hk.prime.pos
  obtain ⟨rows,_,hc,ht⟩ := hs
  obtain ⟨_,H⟩ := limiting_tables hk hc ht (by linarith : l ≠ 0) hb he
  obtain ⟨j,k,e,g,_,hg,hh⟩ := (H _ (inv_pos.mpr hp)).exists
  have pk (x : Word k q) : PosLaw (prodK K k x) :=
    ⟨fun _ => prod_pos (fun _ _ => hk.positive _ _), product_rows hk x⟩
  have fl := max_principle pk (v ∘ g) zero_lt_one hl (fun x => by rw [one_mul,hg];rfl)
  have hit (b : Letters q) : ∃ x, v b = v (g x) := by
    by_contra! hn
    let f : Letters q → ℝ := fun z => if z=b then 1 else 0
    have hu := balanced hp (rows j).code (rows j).idx f
    have hu' : (∑ i, f i) = 1 := by simp [f]
    rw [hu',mul_one] at hu
    have lo : (q:ℝ)^(rows j).length / q ≤
        mismatch (fun x => v ((rows j).code x (rows j).idx)) ((v ∘ g) ∘ pick e) := by
      rw [div_eq_mul_inv,← hu]
      refine sum_le_sum fun x _ => ?_
      simp only [f,Function.comp_apply]
      split
      · rename_i h
        simp [h,hn]
      · split <;> norm_num
    unfold tableError scale at hh
    rw [div_lt_iff₀ (by positivity),inv_mul_eq_div] at hh
    exact (not_lt_of_ge lo) hh
  intro i b
  obtain ⟨x,hx⟩ := hit i
  obtain ⟨y,hy⟩ := hit b
  exact hx.trans ((fl x y).trans hy.symm)

def Window (D : Diagonal K) (ρ : ℝ) : Prop :=
  ∀ i, 0 ≤ D.val i ∧ (Flat (D.vec i) ∨ D.val i ≤ ρ)

theorem base_window (hk : Admissible K) (D : Diagonal K) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∀ s, D.val s ≠ 1 → D.val s ≤ ρ := by
  classical
  haveI : NeZero q := ⟨hk.prime.ne_zero⟩
  let v := fun s => if D.val s = 1 then (1:ℝ)/2 else D.val s
  obtain ⟨s,_,hs⟩ := exists_max_image univ v univ_nonempty
  have hu (i) : v i < 1 := by
    unfold v
    split
    · norm_num
    rename_i hn
    by_contra! h
    have fl := max_principle (P:=K) (fun x => ⟨hk.positive x,hk.stochastic x⟩)
      (D.vec i) zero_lt_one h (fun x => by rw [one_mul,D.eig])
    obtain ⟨b,hb⟩ := D.nonzero i
    apply hn
    apply mul_right_cancel₀ hb
    rw [← D.eig,one_mul,mv]
    simp_rw [fun x => fl x b,← sum_mul,hk.stochastic,one_mul]
  refine ⟨v s,?_,hu s,fun i h => ?_⟩
  · unfold v
    split
    · norm_num
    · exact D.positive hk _
  · simpa only [v,if_neg h] using hs i (mem_univ _)

theorem limit_window (hk : Admissible K) (D : Diagonal K) {ρ : ℝ}
    (hr : 0 < ρ) (hr' : ρ < 1) (hu : ∀ i, D.val i ≠ 1 → D.val i ≤ ρ)
    (hs : LimitRow K a S) (E : Diagonal S) : Window E ρ := by
  intro i
  by_cases hz : E.val i = 0
  · exact ⟨hz.ge,Or.inr (hz.le.trans hr.le)⟩
  obtain ⟨m,s,h⟩ := spectrum_of_limit (D.frame hk) hk hs hz (E.half_nz i)
    (E.small i) (E.half_eigen i)
  change E.val i = ∏ j, D.val (s j) at h
  refine ⟨h.symm ▸ (prod_pos (fun j _ => D.positive hk (s j))).le,?_⟩
  by_cases h1 : 1 ≤ E.val i
  · have hf := flat_mode hk hs h1 (E.small i) (E.half_eigen i)
    exact Or.inl (fun b c => (div_left_inj' (by norm_num : (2:ℝ) ≠ 0)).mp (hf b c))
  right
  obtain ⟨j,hj⟩ : ∃ j, D.val (s j) ≠ 1 := by
    by_contra! he
    simp [he] at h
    exact h1 h.ge
  rw [h, ← mul_prod_erase _ _ (mem_univ j)]
  refine le_trans (mul_le_of_le_one_right (D.positive hk _).le ?_) (hu _ hj)
  apply prod_le_one (fun _ _ => (D.positive hk _).le)
  intro b _
  by_cases hb : D.val (s b) = 1
  · exact hb.le
  · exact (hu _ hb).trans hr'.le

theorem window_base (hk : Admissible K) (D : Diagonal K) {ρ : ℝ}
    (hu : ∀ i, D.val i ≠ 1 → D.val i ≤ ρ) : Window D ρ := by
  haveI : NeZero q := ⟨hk.prime.ne_zero⟩
  intro s
  refine ⟨(D.positive hk s).le, or_iff_not_imp_right.mpr ?_⟩
  intro h
  have hl := not_ne_iff.mp (fun hh => h (hu s hh))
  exact max_principle (P:=K) (fun i => ⟨hk.positive i,hk.stochastic i⟩)
    (D.vec s) zero_lt_one hl.ge (fun i => by rw [one_mul,D.eig])

/-- The same positive lower cutoff and the same relative spectral gap
work for every limiting row in every dimension. -/
theorem uniform_spacing (hk : Admissible K) (D : Diagonal K) :
    ∃ k R : ℝ, 0 < k ∧ 0 < R ∧ R < 1 ∧ (∀ i, k ≤ D.val i) ∧ Window D R ∧
    ∀ (a : ℝ) (S : Kernel q), LimitRow K a S → ∀ E : Diagonal S,
      Window E R ∧ ∀ i j, E.val j < D.val i → E.val j ≤ R * D.val i := by
  classical
  haveI : NeZero q := ⟨hk.prime.ne_zero⟩
  obtain ⟨ρ,hr,hr',hu⟩ := base_window hk D
  obtain ⟨m,_,hm⟩ := exists_min_image univ D.val univ_nonempty
  let k := D.val m
  have hp : 0 < k := D.positive hk m
  obtain ⟨L,hL⟩ := uniform_spectrum (D.frame hk) hk hr hr' hu
    (show 0 < ρ*k by positivity)
  let f (z : ℝ × Letters q) := z.1 / D.val z.2
  let A := insert ρ (((L ×ˢ univ).image f).filter (· < 1))
  obtain ⟨R,hR,hM⟩ := exists_max_image A id ⟨ρ,mem_insert_self _ _⟩
  have hρ : ρ ≤ R := hM _ (mem_insert_self _ _)
  have h1 : R < 1 := by
    rcases mem_insert.mp hR with rfl|h
    · exact hr'
    · exact (mem_filter.mp h).2
  refine ⟨k,R,hp,hr.trans_le hρ,h1,fun i => hm i (mem_univ _),
    window_base hk D (fun i h => (hu i h).trans hρ),?_⟩
  intro a S hs E
  refine ⟨limit_window hk D (hr.trans_le hρ) h1
    (fun i h => (hu i h).trans hρ) hs E,?_⟩
  intro i j hj
  by_cases hd : E.val j < ρ*k
  · exact hd.le.trans (mul_le_mul hρ (hm i (mem_univ _)) hp.le (hr.le.trans hρ))
  have he := hL a S hs _ _ (not_lt.mp hd) (E.half_nz j) (E.small j) (E.half_eigen j)
  rw [← div_le_iff₀ (D.positive hk i)]
  apply hM
  apply mem_insert_of_mem
  refine mem_filter.mpr ⟨mem_image.mpr ⟨(E.val j,i),
    mem_product.mpr ⟨he,mem_univ _⟩,rfl⟩,?_⟩
  exact (div_lt_one (D.positive hk i)).mpr hj

end Indicios.Rigidity
end
#print axioms Indicios.Rigidity.flat_mode
#print axioms Indicios.Rigidity.base_window
#print axioms Indicios.Rigidity.limit_window
#print axioms Indicios.Rigidity.uniform_spacing

end

section

noncomputable section
namespace Indicios.Rigidity
open Finset Filter Topology
variable {q n : ℕ} {K S : Kernel q} {a : ℝ}

abbrev ClassMap (q : ℕ) := Letters q → Letters q
def Respects (b : ClassMap q) (f : Letters q → ℝ) : Prop :=
  ∀ ⦃x y⦄, b x = b y → f x = f y

def fiber (b : ClassMap q) (c : Letters q) (i : Letters q) : ℝ :=
  if b i = c then 1 else 0

def meanOn (b : ClassMap q) (f : Letters q → ℝ) (x : Letters q) :=
  (∑ i, fiber b (b x) i * f i) / (∑ i, fiber b (b x) i)

variable {b : ClassMap q}

theorem fiber_pos (b : ClassMap q) (x : Letters q) : 0 < ∑ i, fiber b (b x) i :=
  sum_pos' (fun _ _ => by unfold fiber; split <;> norm_num)
    ⟨x,mem_univ _,by simp [fiber]⟩

theorem mean_respects (b : ClassMap q) (f : Letters q → ℝ) :
    Respects b (meanOn b f) := by
  intro x y e
  simp only [meanOn,e]

theorem mean_fixed {f : Letters q → ℝ} (h : Respects b f) : meanOn b f = f := by
  ext x
  rw [meanOn,div_eq_iff (fiber_pos _ _).ne',mul_sum]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : b i = b x
  · simp [fiber,hi,h hi]
  · simp [fiber,hi]

theorem mean_self (b : ClassMap q) (f g : Letters q → ℝ) :
    (∑ i, meanOn b f i * g i) = ∑ i, f i * meanOn b g i := by
  simp only [meanOn,Finset.sum_div,sum_mul,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases he : b i = b j
  · simp only [fiber,he,if_true]
    ring
  · simp [fiber,he,Ne.symm he]

theorem mean_test (f : Letters q → ℝ) {g : Letters q → ℝ} (h : Respects b g) :
    (∑ i, meanOn b f i * g i) = ∑ i, f i * g i := by
  rw [mean_self,mean_fixed h]

theorem mean_residual (b : ClassMap q) (f : Letters q → ℝ) :
    (∑ i, (f i - meanOn b f i)^2) ≤ ∑ i, (f i)^2 := by
  have h := mean_test f (mean_respects b f)
  have hu := sum_nonneg (s:=univ) (fun i _ => sq_nonneg (meanOn b f i))
  simp only [sub_sq, sum_add_distrib, sum_sub_distrib, mul_assoc, ← mul_sum]
  simp only [← sq] at h
  linarith

def Lumped (b : ClassMap q) (K S : Kernel q) : Prop :=
  ∀ f, Respects b f → Respects b (mv K f) ∧ mv K f = mv S f

theorem lag_mv (K : Kernel q) (t : ℕ) (f : Letters q → ℝ) :
    mv (atLag K (t+1)) f = mv (atLag K t) (mv K f) := by
  ext i
  simp only [mv,atLag,composeK,sum_mul,mul_sum,mul_assoc]
  rw [sum_comm]

theorem Lumped.powers (h : Lumped b K S) (t : ℕ) :
    Lumped b (atLag K t) (atLag S t) := by
  induction t with
  | zero => exact h
  | succ t ih =>
    intro f hf
    rw [lag_mv,lag_mv S,← (h f hf).2]
    exact ih _ (h f hf).1

theorem dual (hs : ∀ i j, K i j = K j i) (f g : Letters q → ℝ) :
    (∑ i, mv K f i * g i) = ∑ i, f i * mv K g i := by
  simp only [mv,sum_mul,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [hs j i];ring

theorem commute_mean (h : Lumped b K S) (hs : ∀ i j, K i j = K j i) (f : Letters q → ℝ) :
    mv K (meanOn b f) = meanOn b (mv K f) := by
  let u := mv K (meanOn b f)
  let v := meanOn b (mv K f)
  have test (g) (hg : Respects b g) : (∑ i, u i * g i) = ∑ i, v i * g i := by
    unfold u v
    rw [mean_test _ hg, dual hs, dual hs f, mean_test _ (h g hg).1]
  have hu : Respects b u := (h _ (mean_respects _ _)).1
  have hv : Respects b v := mean_respects _ _
  have hh := test (fun i => u i - v i) (fun {i j} hij => congrArg₂ (· - ·) (hu hij) (hv hij))
  have hz : (∑ i, (u i - v i)^2) = 0 := by
    simp only [sq,sub_mul,sum_sub_distrib,hh,sub_self]
  ext i
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp
    ((sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hz i (mem_univ _)))

def shadow (b : ClassMap q) (K : Kernel q) : Kernel q :=
  fun i => meanOn b (K i)

theorem shadow_act (b : ClassMap q) (K : Kernel q) (f : Letters q → ℝ) :
    mv (shadow b K) f = mv K (meanOn b f) := by
  ext i
  exact mean_self b (K i) f

theorem shadow_equal (h : Lumped b K S) :
    shadow b K = shadow b S ∧ ∀ i j x y, b i = b x → b j = b y →
      shadow b K i j = shadow b K x y := by
  have hb (z) : Respects b (fiber b z) := by
    intro i j hij
    simp only [fiber,hij]
  have he (T : Kernel q) (i j) :
      shadow b T i j = mv T (fiber b (b j)) i / (∑ k, fiber b (b j) k) := by
    simp only [shadow,meanOn,mv]
    congr 1
    exact sum_congr rfl fun _ _ => mul_comm _ _
  constructor
  · ext i j
    rw [he,he S,(h _ (hb _)).2]
  · intro i j x y hi hj
    rw [he,he K x,hj,(h _ (hb _)).1 hi]

end Indicios.Rigidity
end
#print axioms Indicios.Rigidity.mean_residual
#print axioms Indicios.Rigidity.Lumped.powers
#print axioms Indicios.Rigidity.commute_mean
#print axioms Indicios.Rigidity.shadow_equal

end

section

noncomputable section
namespace Indicios.Rigidity
open Finset Filter Topology
variable {q n : ℕ} {K S : Kernel q} {a : ℝ}

def norm2 (K : Kernel q) := ∑ i, ∑ j, K i j ^ 2

variable {b : ClassMap q}

theorem parseval (D : Diagonal K) (f : Letters q → ℝ) :
    (∑ s, (∑ j, f j * D.vec s j)^2) = ∑ j, f j ^ 2 := by
  simp only [sq,sum_mul,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  have h (j s) :
      f j * D.vec s j * (f i * D.vec s i) =
      (f i * f j) * (D.vec s i * D.vec s j) := by ring
  simp [h,← mul_sum,D.resolve,mul_ite]

theorem norm_action (T : Kernel q) (f : Letters q → ℝ) :
    (∑ i, (mv T f i)^2) ≤ norm2 T * (∑ i, f i ^ 2) := by
  rw [norm2,sum_mul]
  exact sum_le_sum fun i _ => sum_mul_sq_le_sq_mul_sq univ (T i) f

theorem residual_upper (D : Diagonal K) {p : ℝ} (t : ℕ)
    (h : Lumped b K S) (hpos : ∀ s, 0 ≤ D.val s)
    (hu : ∀ s, ¬Respects b (D.vec s) → D.val s ≤ p) :
    norm2 (atLag K t - shadow b (atLag K t)) ≤ q * (p^(t+1))^2 := by
  let T := atLag K t
  let A := T - shadow b T
  have he (s) : mv A (D.vec s) = fun i =>
      D.val s^(t+1) * (D.vec s i - meanOn b (D.vec s) i) := by
    have h1 : mv A (D.vec s) = mv T (D.vec s) - mv (shadow b T) (D.vec s) := by
      ext i
      simp [A,mv,sub_mul,sum_sub_distrib]
    rw [h1,shadow_act,commute_mean (h.powers t) (D.lag_symm t)]
    ext i
    have hh : mv T (D.vec s) = fun j => D.val s^(t+1) * D.vec s j :=
      funext (D.lag_eigen s t)
    rw [hh,Pi.sub_apply]
    simp only [meanOn,mul_left_comm (fiber _ _ _) (D.val s ^ (t+1)),← mul_sum,
      mul_sub,mul_div_assoc]
  have bound (s) : (∑ i, (mv A (D.vec s) i)^2) ≤ (p^(t+1))^2 := by
    rw [he]
    by_cases hb : Respects b (D.vec s)
    · simp [mean_fixed hb,sq_nonneg]
    simp only [mul_pow,← mul_sum]
    exact (mul_le_of_le_one_right (sq_nonneg _)
      ((mean_residual b _).trans_eq (D.unit s))).trans
      (pow_le_pow_left₀ (pow_nonneg (hpos s) _)
        (pow_le_pow_left₀ (hpos s) (hu s hb) _) _)
  change (∑ i, ∑ j, A i j ^ 2) ≤ _
  simp_rw [← parseval D (A _)]
  rw [sum_comm]
  exact (sum_le_sum (s:=univ) fun s _ => bound s).trans_eq (by simp [Letters])

theorem residual_lower (D : Diagonal K) (s : Letters q) (t : ℕ)
    (h : Lumped b K S) (hs : ¬Respects b (D.vec s)) :
    (D.val s^(t+1))^2 ≤ norm2 (atLag K t - shadow b (atLag K t)) := by
  let f := D.vec s
  let g := fun i => f i - meanOn b f i
  have hn : 0 < ∑ i, g i ^ 2 := by
    apply sum_pos' (fun _ _ => sq_nonneg _)
    by_contra! hz
    have he : f = meanOn b f := funext fun i =>
      sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (hz i (mem_univ i)) (sq_nonneg _)))
    exact hs (show Respects b f by rw [he]; exact mean_respects _ _)
  have hg : meanOn b g = 0 := by
    ext i
    have hh := congrFun (mean_fixed (mean_respects b f)) i
    simp only [meanOn] at hh
    simp only [meanOn,g,mul_sub,sum_sub_distrib,sub_div,hh,Pi.zero_apply,sub_self]
  let T := atLag K t
  have he : mv (T - shadow b T) g = fun i => D.val s^(t+1) * g i := by
    have h1 : mv (T - shadow b T) g = mv T g - mv (shadow b T) g := by
      ext i; simp [mv,sub_mul,sum_sub_distrib]
    have h2 : mv T g = mv T f - mv T (meanOn b f) := by
      ext i; simp [g,mv,mul_sub,sum_sub_distrib]
    have hf : mv T f = fun j => D.val s^(t+1) * f j := funext (D.lag_eigen s t)
    rw [h1,h2,shadow_act,hg,commute_mean (h.powers t) (D.lag_symm t),hf]
    ext i
    simp [g,mv,meanOn,mul_left_comm (fiber _ _ _) (D.val s ^ (t+1)),← mul_sum,
      mul_sub,mul_div_assoc]
  have hh := norm_action (T - shadow b T) g
  rw [he] at hh
  simp only [mul_pow,← mul_sum] at hh
  exact le_of_mul_le_mul_right hh hn

theorem Regular.rows (h : Regular K) (t : ℕ) (i : Letters q) :
    ∑ j, atLag K t i j = 1 := by
  induction t with
  | zero => exact (h.prob i).2
  | succ t ih =>
    rw [atLag]
    unfold composeK
    rw [sum_comm]
    simp_rw [← mul_sum,fun c => (h.prob c).2,mul_one,ih]

theorem Regular.cols (h : Regular K) (i : Letters q) : ∑ j, K j i = 1 := by
  simp_rw [fun j => h.symm j i]
  exact (h.prob i).2

theorem power_flat (hp : 0 < (q:ℝ)) (h : Regular K) (D : Diagonal K)
    {R : ℝ} (hr : 0 < R) (hr' : R < 1) (hw : Window D R)
    (t : ℕ) (i j : Letters q) :
    |atLag K t i j - 1/q| ≤ R^(t+1) := by
  classical
  let d (s) := if Flat (D.vec s) then (0:ℝ) else D.val s^(t+1)
  have bd (s) : 0 ≤ d s ∧ d s ≤ R^(t+1) := by
    unfold d
    split
    · exact ⟨le_rfl,by positivity⟩
    · rename_i hn
      exact ⟨pow_nonneg (hw s).1 _,pow_le_pow_left₀ (hw s).1 ((hw s).2.resolve_left hn) _⟩
  have hz (s) (hn : ¬ Flat (D.vec s)) : (∑ x, D.vec s x) = 0 := by
    have he : (∑ x, mv K (D.vec s) x) = ∑ x, D.vec s x := by
      unfold mv
      rw [sum_comm]
      simp_rw [← sum_mul,h.cols,one_mul]
    simp_rw [D.eig,← mul_sum] at he
    exact (mul_eq_zero.mp (show (D.val s - 1)*(∑ x, D.vec s x)=0 by
      rw [sub_mul,one_mul,he,sub_self])).resolve_left
        (sub_ne_zero.mpr (lt_of_le_of_lt ((hw s).2.resolve_left hn) hr').ne)
  have eq : atLag K t i j - 1/q = ∑ s, d s * D.vec s i * D.vec s j := by
    rw [← h.rows t i]
    simp_rw [D.expand]
    rw [sum_comm (f:=fun k s => D.val s^(t+1) * D.vec s i * D.vec s k),
      Finset.sum_div,← sum_sub_distrib]
    refine sum_congr rfl fun s _ => ?_
    by_cases hf : Flat (D.vec s)
    · simp only [d,if_pos hf,fun k => hf k j,sum_const,card_univ,Letters,
        Fintype.card_fin,nsmul_eq_mul]
      field_simp
    · rw [← mul_sum,hz s hf]
      simp [d,hf]
  rw [eq]
  have col (x) : ∑ s, D.vec s x ^ 2 = 1 := by simpa [sq] using D.resolve x x
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ s, (R^(t+1)/2) * (D.vec s i ^ 2 + D.vec s j ^ 2) := by
      refine sum_le_sum fun s _ => ?_
      rw [mul_assoc,abs_mul,abs_of_nonneg (bd s).1]
      refine (mul_le_mul_of_nonneg_right (bd s).2 (abs_nonneg _)).trans ?_
      have hu : |D.vec s i * D.vec s j| ≤ (D.vec s i ^ 2 + D.vec s j ^ 2)/2 :=
        abs_le.mpr ⟨by nlinarith [sq_nonneg (D.vec s i + D.vec s j)],
          by nlinarith [sq_nonneg (D.vec s i - D.vec s j)]⟩
      exact (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ R^(t+1))).trans_eq (by ring)
    _ = _ := by rw [← mul_sum,sum_add_distrib,col,col];ring

end Indicios.Rigidity
end
#print axioms Indicios.Rigidity.parseval
#print axioms Indicios.Rigidity.residual_upper
#print axioms Indicios.Rigidity.residual_lower
#print axioms Indicios.Rigidity.power_flat

end

section

noncomputable section
namespace Indicios.Rigidity
open Finset Filter Topology
variable {q n : ℕ} {K S : Kernel q} {a : ℝ}

variable {b : ClassMap q}

theorem Lumped.flip (h : Lumped b K S) : Lumped b S K := by
  intro f hf
  rw [← (h f hf).2]
  exact ⟨(h f hf).1,rfl⟩

def boxes (b : ClassMap q) : Cell q → Cell q := fun z => (b z.1,b z.2)

theorem block_law (h : Lumped b K S) (w : Cell q) :
    (∑ z, if boxes b z = w then pairLaw K z else 0) =
      ∑ z, if boxes b z = w then pairLaw S z else 0 := by
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  have eq (T : Kernel q) :
      (∑ j, if boxes b (i,j) = w then pairLaw T (i,j) else 0) =
        if b i = w.1 then mv T (fiber b w.2) i / q else 0 := by
    rcases w with ⟨u,v⟩
    by_cases he : b i = u
    · simp [boxes,he,mv,fiber,pairLaw,mul_ite,Finset.sum_div,ite_div]
    · simp [boxes,he]
  have hw : Respects b (fiber b w.2) := by
    intro x y e
    simp only [fiber,e]
  rw [eq,eq S,(h _ hw).2]

theorem prob_power (hp : (0:ℝ) < q) (h : Regular K) (t : ℕ) :
    (∑ z, past K t z) = 1 := by
  rw [Fintype.sum_prod_type]
  simp [past,pairLaw,← Finset.sum_div,h.rows,Letters]
  field_simp

theorem scale_error (b : ClassMap q) (T : Kernel q) :
    sqDist (pairLaw T) (pairLaw (shadow b T)) =
      norm2 (T - shadow b T) / (q:ℝ)^2 := by
  rw [sqDist,Fintype.sum_prod_type]
  simp only [norm2,pairLaw,← sub_div,div_pow,Finset.sum_div,Pi.sub_apply]

theorem scaled_flat (hp : (0:ℝ) < q) (T : Kernel q) {r : ℝ}
    (h : ∀ i j, |T i j - 1/q| ≤ r) (i : Cell q) :
    |(q:ℝ)^2 * pairLaw T i - 1| ≤ q*r := by
  have he : (q:ℝ)^2 * pairLaw T i - 1 = q*(T i.1 i.2 - 1/q) := by
    unfold pairLaw
    field_simp
    ring
  rw [he,abs_mul,abs_of_pos hp]
  exact mul_le_mul_of_nonneg_left (h _ _) hp.le

theorem mean_flat (b : ClassMap q) (T : Kernel q) {r : ℝ}
    (h : ∀ i j, |T i j - 1/q| ≤ r) (i j : Letters q) :
    |shadow b T i j - 1/q| ≤ r := by
  let f := fiber b (b j)
  have hp : 0 < ∑ k, f k := fiber_pos _ _
  have eq : shadow b T i j - 1/q =
      (∑ k, f k * (T i k - 1/q)) / ∑ k, f k := by
    simp only [shadow,meanOn,mul_sub,sum_sub_distrib,← sum_mul,sub_div]
    change _ = _ - (∑ k, f k) * (1/(q:ℝ)) / ∑ k, f k
    rw [mul_div_cancel_left₀ _ hp.ne']
  rw [eq,abs_div,abs_of_pos hp,div_le_iff₀ hp,mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => ?_)
  have hf : 0 ≤ f k := by unfold f fiber; split <;> norm_num
  rw [abs_mul,abs_of_nonneg hf,mul_comm r]
  exact mul_le_mul_of_nonneg_left (h _ _) hf

/-- It suffices to exhibit a common quotient. One missing direction costs
a whole squared eigenvalue, even if an eigenspace has high multiplicity. -/
theorem cut_of_quotient (hk : Admissible K) (hs : Regular S)
    (D : Diagonal K) (E : Diagonal S) {k R : ℝ} (hr : 0 < R) (hr' : R < 1)
    (hw : Window D R) (he : Window E R) (h : Lumped b K S)
    (hb : ∀ i, b (b i) = b i) (s : Letters q)
    (hk' : k ≤ D.val s) (hn : ¬ Respects b (D.vec s))
    (hK : ∀ i, ¬Respects b (D.vec i) → D.val i ≤ D.val s)
    (hS : ∀ j, ¬Respects b (E.vec j) → E.val j ≤ R * D.val s) :
    Cut K S k R := by
  have hp : (0:ℝ) < q := by exact_mod_cast hk.prime.pos
  let m := fun t => pairLaw (shadow b (atLag K t))
  refine ⟨D.val s,0,boxes b,m,hk',?_⟩
  intro t
  let β := D.val s
  have hβ : 0 < β := D.positive hk s
  have hq := h.powers t
  obtain ⟨eq,fix⟩ := shadow_equal hq
  have hm : m t ∘ boxes b = pairLaw (shadow b (atLag K t)) := by
    ext z
    exact congrArg (fun w : ℝ => w/q) (fix _ _ _ _ (hb z.1) (hb z.2))
  have fp := power_flat hp (regular_base hk) D hr hr' hw t
  have fs := power_flat hp hs E hr hr' he t
  have first := residual_lower D s t h hn
  have second := residual_upper D t h (fun i => (hw i).1) hK
  have third := residual_upper E t h.flip (fun i => (he i).1) hS
  let z := (β^(t+1)/(q:ℝ))^2
  have third' : sqDist (past S t) (m t ∘ boxes b) ≤ (q:ℝ)*R^(t+1)*z := by
    rw [hm,eq,past,scale_error]
    refine (div_le_div_of_nonneg_right third (sq_nonneg _)).trans ?_
    have hu := pow_le_one₀ hr.le hr'.le (n:=t+1)
    have hl := pow_nonneg hr.le (t+1)
    calc
      _ = (q:ℝ)*R^(t+1)*z * R^(t+1) := by unfold z β; rw [mul_pow];ring
      _ ≤ _ := mul_le_of_le_one_right (by unfold z; positivity) hu
  refine ⟨prob_power hp hs t,block_law hq,?_,scaled_flat hp _ fp,scaled_flat hp _ fs,
    ?_,?_,?_,?_⟩
  · rw [hm]
    exact scaled_flat hp _ (mean_flat b _ fp)
  · rw [hm,past,scale_error,Nat.cast_zero,zero_add,one_mul,div_pow]
    exact div_le_div_of_nonneg_right first (sq_nonneg _)
  · simpa only [Nat.cast_zero,zero_add] using third'
  · rw [hm,past,scale_error,div_pow,← mul_div_assoc]
    exact div_le_div_of_nonneg_right second (sq_nonneg _)
  · exact third'.trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hp.le
      (pow_le_one₀ hr.le hr'.le)) (sq_nonneg _))

theorem Regular.rename (hs : Regular S) (σ : Equiv.Perm (Letters q)) :
    Regular (renamed S σ) :=
  ⟨fun _ _ => hs.symm _ _,fun i => ⟨fun _ => (hs.prob _).1 _,
    (σ.symm.sum_comp (S (σ.symm i))).trans (hs.prob _).2⟩⟩

def Diagonal.rename (E : Diagonal S) (σ : Equiv.Perm (Letters q)) :
    Diagonal (renamed S σ) where
  val := E.val
  vec s := E.vec s ∘ σ.symm
  eig s x := (σ.symm.sum_comp (fun y => S (σ.symm x) y * E.vec s y)).trans (E.eig s _)
  resolve x y := by simpa only [Function.comp_apply,σ.symm.injective.eq_iff]
                      using E.resolve (σ.symm x) (σ.symm y)
  ortho s t := (σ.symm.sum_comp (fun y => E.vec s y * E.vec t y)).trans (E.ortho s t)

theorem some_missing (D : Diagonal K) (hn : ¬Function.Injective b) :
    ∃ s, ¬Respects b (D.vec s) := by
  by_contra! h
  apply hn
  intro x y hxy
  by_contra he
  have hx := D.resolve x y
  simp only [fun s => h s hxy,D.resolve,if_pos (rfl : y=y),if_neg he] at hx
  norm_num at hx

/-- All high modes seen by S must factor through the common classes.
This condition does not require matching bases, ranks, or labels in advance. -/
def QuotientCriterion (D : Diagonal K) : Prop :=
  ∀ a : ℝ, 0 < a → ∀ S, LimitRow K a S → ∀ E : Diagonal S,
    ∃ (σ : Equiv.Perm (Letters q)) (b : ClassMap q),
      (∀ x, b (b x) = b x) ∧ ¬Function.Injective b ∧ Lumped b K (renamed S σ) ∧
      ∀ j, (∀ i, E.val j < D.val i → Respects b (D.vec i)) →
        Respects b (E.vec j ∘ σ.symm)

theorem first_deficit_of_quotients (hk : Admissible K) (D : Diagonal K)
    (h : QuotientCriterion D) : FirstDeficit K := by
  classical
  obtain ⟨k,R,hp,hr,hr',hmin,hw,H⟩ := uniform_spacing hk D
  refine ⟨k,R,hp,hr,hr',?_⟩
  intro a ha S hs
  have ht := regular_limit hk hs
  obtain ⟨E⟩ := diagonal_exists ht.symm
  obtain ⟨σ,b,hb,hn,hl,he⟩ := h a ha S hs E
  obtain ⟨w,hw'⟩ := some_missing D hn
  let J := univ.filter fun i => ¬Respects b (D.vec i)
  obtain ⟨s,hs',hmax⟩ := exists_max_image J D.val ⟨w,mem_filter.mpr ⟨mem_univ _,hw'⟩⟩
  have hi (i) (hh : ¬Respects b (D.vec i)) := hmax i (mem_filter.mpr ⟨mem_univ _,hh⟩)
  obtain ⟨hE,hR⟩ := H a S hs E
  have Hwin : Window (E.rename σ) R := by
    intro i
    exact ⟨(hE i).1,(hE i).2.imp_left fun f x y => f (σ.symm x) (σ.symm y)⟩
  refine ⟨σ,cut_of_quotient hk (ht.rename σ) D (E.rename σ) hr hr' hw Hwin
    hl hb s (hmin s) (mem_filter.mp hs').2 hi ?_⟩
  intro j hj
  apply hR s j
  by_contra! hge
  apply hj
  apply he j
  intro i hlt
  by_contra he'
  exact not_lt_of_ge ((hi i he').trans hge) hlt

theorem stable_of_quotients (hk : Admissible K) (D : Diagonal K)
    (h : QuotientCriterion D) : Stable K :=
  stable_of_first_deficit hk (first_deficit_of_quotients hk D h)

end Indicios.Rigidity
end
#print axioms Indicios.Rigidity.block_law
#print axioms Indicios.Rigidity.cut_of_quotient
#print axioms Indicios.Rigidity.first_deficit_of_quotients
#print axioms Indicios.Rigidity.stable_of_quotients

end

section

noncomputable section
namespace Indicios.Rigidity
open Finset Filter Topology
variable {q n : ℕ} {K S : Kernel q} {a : ℝ}

open scoped Classical

abbrev Graph (q : ℕ) := Set (Cell q)
def outside (G : Graph q) (x y : Letters q) : ℝ :=
  if (x,y) ∈ G then 0 else 1

def spill (G : Graph q) (r : Row q) (j : Fin r.length) :=
  (∑ x, outside G (x j) (r.code x r.idx)) / scale r

variable {rows : ℕ → Row q} {G : Graph q}
def Recurs (rows : ℕ → Row q) (G : Graph q) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ m ≥ N, ∃ j, spill G (rows m) j < ε

structure Least (rows : ℕ → Row q) (G : Graph q) : Prop where
  many : Recurs rows G
  minimal : ∀ H : Graph q, Recurs rows H → H ⊆ G → G = H

theorem least_exists (rows : ℕ → Row q) : ∃ G, Least rows G := by
  have hu : Recurs rows Set.univ := by
    intro ε he N
    refine ⟨N,le_rfl,(rows N).idx,?_⟩
    simpa [spill,outside] using he
  obtain ⟨G,hg,hmin⟩ := Set.Finite.exists_minimal_wrt id {G | Recurs rows G}
    (Set.toFinite _) ⟨_,hu⟩
  exact ⟨G,hg,hmin⟩

theorem Recurs.pick (h : Recurs rows G) {ε : ℝ} (he : 0 < ε) {p : ℕ → Prop}
    (hp : ∀ᶠ m in atTop, p m) :
    ∃ m, p m ∧ ∃ j, spill G (rows m) j < ε := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 hp
  obtain ⟨m,hm,hj⟩ := h ε he N
  exact ⟨m,hN m hm,hj⟩

/-- An observation of a recurrent graph can be required to give a
uniformly positive mass to every edge of the least such graph. -/
theorem Least.threshold (h : Least rows G) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ m in atTop, ∀ j, ∀ H : Graph q,
      spill H (rows m) j < d → H ⊆ G → G ⊆ H := by
  have hf (H : Graph q) : ∃ d : ℝ, 0 < d ∧ ∀ᶠ m in atTop, ∀ j,
      spill H (rows m) j < d → H ⊆ G → G ⊆ H := by
    by_cases hh : Recurs rows H
    · exact ⟨1,zero_lt_one,Eventually.of_forall fun _ _ _ hs => (h.minimal H hh hs).le⟩
    unfold Recurs at hh
    push_neg at hh
    obtain ⟨d,hd,N,hN⟩ := hh
    exact ⟨d,hd,eventually_atTop.mpr ⟨N,fun m hm j hj => (not_lt_of_ge (hN m hm j) hj).elim⟩⟩
  choose d hd hu using hf
  obtain ⟨H,_,hm⟩ := exists_min_image univ d univ_nonempty
  refine ⟨d H,hd H,?_⟩
  filter_upwards [eventually_all.mpr hu] with m hM
  exact fun j A ha => hM A j (ha.trans_le (hm A (mem_univ _)))

def Paired {V : Type} (G : Graph q) (f g : Letters q → V) : Prop :=
  ∀ x y, (x,y) ∈ G → f x = g y

def AgreeError {V : Type} [DecidableEq V] (r : Row q) (j : Fin r.length)
    (f g : Letters q → V) :=
  (∑ x, if f (x j) = g (r.code x r.idx) then (0:ℝ) else 1) / scale r

variable {V : Type} [DecidableEq V] {f g : Letters q → V}

theorem Paired.bound (h : Paired G f g) (r : Row q) (j : Fin r.length) :
    AgreeError r j f g ≤ spill G r j := by
  refine div_le_div_of_nonneg_right (sum_le_sum fun x _ => ?_) (by unfold scale; positivity)
  unfold outside
  split
  · split <;> norm_num
  · rename_i hh
    exact le_of_eq (if_neg (mt (h _ _) hh)).symm

theorem refine_spill (G : Graph q) (r : Row q) (j : Fin r.length)
    (f g : Letters q → V) :
    spill (G ∩ {z | f z.1 = g z.2}) r j ≤ spill G r j + AgreeError r j f g := by
  unfold spill AgreeError
  rw [← add_div,← sum_add_distrib]
  refine div_le_div_of_nonneg_right (sum_le_sum fun x _ => ?_) (by unfold scale; positivity)
  simp only [outside,Set.mem_inter_iff,Set.mem_setOf_eq]
  split_ifs <;> norm_num
  tauto

theorem Least.recognize (h : Least rows G) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ m in atTop, ∀ j, spill G (rows m) j < d →
      ∀ u v : Letters q → ℝ, AgreeError (rows m) j u v < d → Paired G u v := by
  obtain ⟨d,hd,H⟩ := h.threshold
  refine ⟨d/2,by positivity,?_⟩
  filter_upwards [H] with m hm
  intro j hj u v huv x y hxy
  have he := (refine_spill G (rows m) j u v).trans_lt (show _ < d by linarith)
  exact (hm j _ he Set.inter_subset_left hxy).2

theorem match_counts (hp : (0:ℝ) < q) (r : Row q) (j : Fin r.length)
    (he : AgreeError r j f g < 1/((q:ℝ)*q)) (c : V) : count f c = count g c := by
  let e : Fin 1 ↪ Fin r.length := ⟨fun _ => j,fun _ _ _ => Subsingleton.elim _ _⟩
  let F (x : Word 1 q) := f (x 0)
  have h : vectorError r g e F < 1/((q:ℝ)*(q:ℝ)^1) := by
    rw [pow_one]; exact he
  have eq := joint_counts hp r g e F h c
  have hh : count F c = count f c := by
    let E : Letters q ≃ Word 1 q :=
      ⟨fun a _ => a,fun x => x 0,fun _ => rfl,fun x => funext fun i => congrArg x (Subsingleton.elim _ _)⟩
    exact (E.sum_comp (fun x => if F x=c then 1 else (0:ℕ))).symm
  rw [hh,pow_one] at eq
  exact Nat.eq_of_mul_eq_mul_left (by exact_mod_cast hp : 0<q) eq

theorem align_graph (hp : (0:ℝ) < q) (h : Recurs rows G) (hf : Paired G f g) :
    ∃ σ : Equiv.Perm (Letters q), ∀ i, g i = f (σ i) := by
  obtain ⟨m,_,j,hj⟩ := h _ (by positivity : 0 < 1/((q:ℝ)*q)) 0
  exact align (fun c => (match_counts hp _ _ ((hf.bound (rows m) j).trans_lt hj) c).symm)

omit [DecidableEq V] in
theorem Paired.post {W : Type} (h : Paired G f g) (u : V → W) :
    Paired G (u ∘ f) (u ∘ g) := fun i j he => congrArg u (h i j he)

structure Classes (G : Graph q) (σ : Equiv.Perm (Letters q)) (b : ClassMap q) : Prop where
  idem : ∀ x, b (b x) = b x
  links : Paired G b (b ∘ σ)
  exactness : ∀ u v : Letters q → ℝ, Paired G u v → Respects b u ∧ u = v ∘ σ.symm

theorem classes_exist (hp : (0:ℝ) < q) (h : Recurs rows G) :
    ∃ (σ : Equiv.Perm (Letters q)) (b : ClassMap q), Classes G σ b := by
  haveI : NeZero q := ⟨(by exact_mod_cast hp.ne' : q ≠ 0)⟩
  let I := {z : (Letters q → ℝ) × (Letters q → ℝ) // Paired G z.1 z.2}
  let u (x : Letters q) (i : I) := i.val.1 x
  let v (y : Letters q) (i : I) := i.val.2 y
  have huv : Paired G u v := fun x y hxy => funext fun i => i.property x y hxy
  obtain ⟨σ,hσ⟩ := align_graph hp h huv
  let b := Function.invFun u ∘ u
  have hb (x) : u (b x) = u x := Function.apply_invFun_apply
  refine ⟨σ,b,fun x => congrArg (Function.invFun u) (hb x),?_,?_⟩
  · exact fun x y hxy => congrArg (Function.invFun u) ((huv x y hxy).trans (hσ y))
  intro f g p
  let r : I := ⟨(f,g),p⟩
  constructor
  · exact fun {x y} e => congrFun ((hb x).symm.trans ((congrArg u e).trans (hb y))) r
  · ext x
    have hy := hσ (σ.symm x)
    rw [Equiv.apply_symm_apply] at hy
    exact congrFun hy.symm r

end Indicios.Rigidity
end
#print axioms Indicios.Rigidity.least_exists
#print axioms Indicios.Rigidity.Least.recognize
#print axioms Indicios.Rigidity.match_counts
#print axioms Indicios.Rigidity.classes_exist

end

section

noncomputable section
namespace Indicios.Rigidity
open Finset Filter Topology
variable {q n : ℕ} {K S : Kernel q} {a : ℝ}
def transportError (K : Kernel q) (r : Row q) (v : Letters q → ℝ) (l : Letters q → ℝ) :=
  (∑ x, (mv (prodK K r.length) (fun y => v (r.code y r.idx)) x - l (r.code x r.idx))^2) / scale r

def transportDiff (M : Kernel q) (v : Letters q → ℝ) (l : Letters q → ℝ) :=
  ∑ b, (mv M v b - l b)^2

theorem transportTest (hp : (0:ℝ) < q) (K : Kernel q) (r : Row q) (v : Letters q → ℝ)
    (l : Letters q → ℝ) : transportError K r v l ≤
      2 * (∑ b, v b ^ 2) * r.cost K + 2 * (q:ℝ)⁻¹ * transportDiff (r.kernel K) v l := by
  let F := r.code
  let i := r.idx
  let W := ∑ b, v b ^ 2
  let R := r.kernel K
  let X (x) := F x i
  let T := prodK K r.length
  let d (x b) := marg (future K F x) i b - R (X x) b
  have hu (x) : mv T (v ∘ X) x - mv R v (X x) = ∑ b, v b * d x b := by
    have e : (∑ b, marg (future K F x) i b * v b) = mv T (v ∘ X) x := by
      unfold marg
      rw [push_expect,← Equiv.sum_comp F]
      simp [future,mv,T,X]
    rw [← e,mv,← sum_sub_distrib]
    exact sum_congr rfl fun b _ => by unfold d; ring
  have step (x) : (mv T (v ∘ X) x - l (X x))^2 ≤
      2*W*(∑ b, d x b ^ 2) + 2*(mv R v (X x) - l (X x))^2 := by
    have h := sum_mul_sq_le_sq_mul_sq univ v (d x)
    rw [← hu] at h
    unfold W
    linarith only [h,sq_nonneg (mv T (v ∘ X) x - 2*mv R v (X x) + l (X x))]
  have h := sum_le_sum (s:=univ) fun x _ => step x
  rw [sum_add_distrib,← mul_sum,← mul_sum] at h
  have hz : (∑ x, (mv R v (X x) - l (X x))^2) =
      scale r * (q:ℝ)⁻¹ * transportDiff R v l :=
    balanced hp F i (fun b => (mv R v b - l b)^2)
  rw [hz] at h
  have hn : 0 < scale r := by unfold scale; positivity
  rw [transportError,div_le_iff₀ hn]
  refine le_trans h (le_of_eq ?_)
  change 2*W * errEnergy K F i R + 2*(scale r * (q:ℝ)⁻¹ * transportDiff R v l) =
    (2*W * (errEnergy K F i R / scale r) + 2*(q:ℝ)⁻¹ * transportDiff R v l)*scale r
  field_simp
  ring

theorem limit_transportError (hp : (0:ℝ) < q) {rows : ℕ → Row q} {S : Kernel q}
    (he : Tendsto (fun j => (rows j).cost K) atTop (𝓝 0))
    (hs : Tendsto (fun j => (rows j).kernel K) atTop (𝓝 S))
    {v : Letters q → ℝ} {l : Letters q → ℝ} (hv : ∀ a, mv S v a = l a) :
    Tendsto (fun j => transportError K (rows j) v l) atTop (𝓝 0) := by
  have ht (a) : Tendsto (fun j => mv ((rows j).kernel K) v a) atTop (𝓝 (l a)) := by
    rw [← hv]
    exact tendsto_finset_sum _ fun b _ =>
      (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hs a) b).mul_const (v b)
  have hd : Tendsto (fun j => transportDiff ((rows j).kernel K) v l) atTop (𝓝 0) := by
    have hg (a) : Tendsto (fun j => (mv ((rows j).kernel K) v a - l a)^2) atTop (𝓝 0) := by
      simpa using ((ht a).sub_const (l a)).pow 2
    simpa [transportDiff] using tendsto_finset_sum univ (fun a _ => hg a)
  have hu := (he.const_mul (2*(∑ b, v b ^ 2))).add (hd.const_mul (2*(q:ℝ)⁻¹))
  rw [mul_zero,mul_zero,add_zero] at hu
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
    (fun j => div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (by unfold scale; positivity))
    (fun j => transportTest hp K (rows j) v l)



variable {rows : ℕ → Row q} {G : Graph q}

theorem transport_bound (hk : Admissible K) (S : Kernel q) (f g : Letters q → ℝ) :
    ∃ p B : ℝ, 0 < p ∧ 0 < B ∧ ∀ (r : Row q) j,
      p * AgreeError r j (mv K f) (mv S g) ≤
        2*B * AgreeError r j f g + 2*transportError K r g (mv S g) := by
  haveI : NeZero q := ⟨hk.prime.ne_zero⟩
  let w (z : Cell q) := if mv K f z.1 = mv S g z.2 then 1 else (mv K f z.1 - mv S g z.2)^2
  let v (z : Cell q) := (f z.1 - g z.2)^2 + 1
  obtain ⟨a,_,ha⟩ := exists_min_image univ w univ_nonempty
  obtain ⟨b,_,hb⟩ := exists_max_image univ v univ_nonempty
  refine ⟨w a,v b,?_,by unfold v; positivity,?_⟩
  · unfold w
    split
    · exact zero_lt_one
    · exact sq_pos_of_ne_zero (sub_ne_zero.mpr (by assumption))
  intro r j
  let T := prodK K r.length
  let u (x : Word r.length q) := f (x j)
  let l (x : Word r.length q) := g (r.code x r.idx)
  have act (x) : mv T u x = mv K f (x j) :=
    observe_tensor (fun i => K (x i)) (fun i => hk.stochastic _) j f
  have lo (x : Word r.length q) :
      w a * (if mv K f (x j) = mv S g (r.code x r.idx) then (0:ℝ) else 1) ≤
        2*(mv T u x - mv T l x)^2 + 2*(mv T l x - mv S g (r.code x r.idx))^2 := by
    rw [act,sub_sq_comm (mv T l x) (mv S g _)]
    refine le_trans ?_ (twice_sq _ _ _)
    split
    · rw [mul_zero];exact sq_nonneg _
    · rename_i h
      rw [mul_one]
      simpa only [w, if_neg h] using ha (x j,r.code x r.idx) (mem_univ _)
  have hi (x : Word r.length q) :
      (u x - l x)^2 ≤ v b * (if f (x j) = g (r.code x r.idx) then (0:ℝ) else 1) := by
    split
    · rename_i h
      simp [u,l,h]
    · rw [mul_one]
      exact (le_add_of_nonneg_right zero_le_one).trans (hb (x j,r.code x r.idx) (mem_univ _))
  have low := sum_le_sum (s:=univ) fun x _ => lo x
  have high := (contraction hk u l).trans (sum_le_sum (s:=univ) fun x _ => hi x)
  rw [← mul_sum] at high
  rw [← mul_sum,sum_add_distrib,← mul_sum,← mul_sum] at low
  unfold AgreeError transportError
  rw [← mul_div_assoc,← mul_div_assoc,← mul_div_assoc,← add_div,mul_assoc 2 (v b)]
  apply div_le_div_of_nonneg_right _ (by unfold scale; positivity)
  apply low.trans
  exact add_le_add (mul_le_mul_of_nonneg_left high (by norm_num)) le_rfl

theorem Paired.evolves (hk : Admissible K)
    (he : Tendsto (fun j => (rows j).cost K) atTop (𝓝 0))
    (hs : Tendsto (fun j => (rows j).kernel K) atTop (𝓝 S))
    (hG : Least rows G) {f g : Letters q → ℝ} (hf : Paired G f g) :
    Paired G (mv K f) (mv S g) := by
  have hp : (0:ℝ) < q := by exact_mod_cast hk.prime.pos
  obtain ⟨p,B,hp',hB,H⟩ := transport_bound hk S f g
  obtain ⟨d,hd,hd'⟩ := hG.recognize
  have hu := limit_transportError hp he hs (v:=g) (l:=mv S g) (fun _ => rfl)
  obtain ⟨m,⟨hm,hm'⟩,j,hj⟩ := hG.many.pick
    (show 0 < min d (p*d/(4*B)) by positivity)
    (hd'.and (hu.eventually (gt_mem_nhds (show 0 < p*d/4 by positivity))))
  obtain ⟨hj',hj''⟩ := lt_min_iff.mp hj
  apply hm j hj'
  have hl := (lt_div_iff₀ (by positivity : 0 < 4*B)).mp
    ((hf.bound (rows m) j).trans_lt hj'')
  exact lt_of_mul_lt_mul_left (by linarith only [H (rows m) j,hl,hm']) hp'.le

theorem Classes.quotient (hk : Admissible K)
    (he : Tendsto (fun j => (rows j).cost K) atTop (𝓝 0))
    (hs : Tendsto (fun j => (rows j).kernel K) atTop (𝓝 S))
    (hG : Least rows G) {b : ClassMap q} {σ : Equiv.Perm (Letters q)}
    (hc : Classes G σ b) : Lumped b K (renamed S σ) := by
  intro f hf
  have hu : Paired G f (f ∘ σ) := fun x y hxy => hf (hc.links x y hxy)
  obtain ⟨h1,h2⟩ := hc.exactness _ _ (hu.evolves hk he hs hG)
  refine ⟨h1,h2.trans ?_⟩
  ext i
  have h := σ.symm.sum_comp (fun j => S (σ.symm i) j * f (σ j))
  simpa only [Function.comp_apply,Equiv.apply_symm_apply,mv,renamed] using h.symm

theorem Classes.not_injective (ha : 0 < a) (hfar : ∀ n, (rows n).far a)
    (hG : Least rows G) {b : ClassMap q} {σ : Equiv.Perm (Letters q)}
    (hc : Classes G σ b) : ¬ Function.Injective b := by
  intro hi
  obtain ⟨m,_,j,hj⟩ := hG.many a ha 0
  apply not_le_of_gt (hfar m j σ.symm)
  refine le_trans ?_ hj.le
  unfold rowErr spill scale
  refine div_le_div_of_nonneg_right (sum_le_sum fun x _ => ?_) (by positivity)
  unfold outside miss
  split
  · split <;> norm_num
  · rename_i hh
    rw [if_neg]
    intro h
    apply hh
    exact σ.eq_symm_apply.mpr (hi (hc.links _ _ h)).symm

end Indicios.Rigidity
end
#print axioms Indicios.Rigidity.transport_bound
#print axioms Indicios.Rigidity.Paired.evolves
#print axioms Indicios.Rigidity.Classes.quotient
#print axioms Indicios.Rigidity.Classes.not_injective

end

section

noncomputable section
namespace Indicios.Rigidity
open Finset Filter Topology
variable {q n : ℕ} {K S : Kernel q} {a : ℝ}

variable {k : ℕ}

def splitWord (i : Fin (k+1)) : Letters q × Word k q ≃ Word (k+1) q :=
  Fin.insertNthEquiv (fun _ => Letters q) i

theorem split_coord (i : Fin (k+1)) (a : Letters q) (z : Word k q) :
    splitWord i (a,z) i = a := by simp [splitWord]

theorem split_law (i : Fin (k+1)) (K : Kernel q) (x y : Letters q) (z w : Word k q) :
    prodK K (k+1) (splitWord i (x,z)) (splitWord i (y,w)) =
      K x y * prodK K k z w := by
  rw [prodK,Fin.prod_univ_succAbove _ i]
  simp [splitWord,prodK]

theorem split_eigen {l : ℝ} {H : Word (k+1) q → ℝ}
    (he : ∀ x, mv (prodK K (k+1)) H x = l * H x) (i : Fin (k+1)) :
    JointEigen K (prodK K k) l (fun a z => H (splitWord i (a,z))) := by
  intro x z
  rw [← he,mv,← (splitWord i).sum_comp,Fintype.sum_prod_type]
  simp only [split_law,mul_assoc,mul_sum]

theorem insert_input (hk : Admissible K) (j : Fin n)
    {l : ℝ} (e : Fin k ↪ Fin n) (H : Word k q → ℝ)
    (he : ∀ x, mv (prodK K k) H x = l * H x) :
    ∃ (m : ℕ) (u : Fin (m+1) ↪ Fin n) (i : Fin (m+1)) (W : Word (m+1) q → ℝ),
      m ≤ k ∧ u i = j ∧ (∀ x, mv (prodK K (m+1)) W x = l * W x) ∧
      ∀ x, W (pick u x) = H (pick e x) := by
  by_cases hi : ∃ i, e i = j
  · cases k with
    | zero => exact (Fin.elim0 hi.choose)
    | succ k =>
      obtain ⟨i,h⟩ := hi
      exact ⟨k,e,i,H,Nat.le_succ k,h,he,fun _ => rfl⟩
  push_neg at hi
  let u : Fin (k+1) ↪ Fin n := ⟨Fin.cons j e, by
    intro x y
    refine Fin.cases ?_ (fun a => ?_) x <;> refine Fin.cases ?_ (fun b => ?_) y
    · exact fun _ => rfl
    · simp [Ne.symm (hi _)]
    · simp [hi]
    · simp [e.injective.eq_iff]⟩
  let p : Fin k ↪ Fin (k+1) := ⟨Fin.succ, Fin.succ_injective _⟩
  refine ⟨k,u,0,H ∘ pick p,le_rfl,by simp [u],fun x => ?_,?_⟩
  · rw [move_pick hk,he];rfl
  · intro x
    apply congrArg H
    ext a
    simp [pick,p,u]

def sliceAt (i : Fin (k+1)) (W : Word (k+1) q → ℝ) (a : Letters q) (z : Word k q) :=
  W (splitWord i (a,z))

theorem slice_counts (hq : q.Prime) (i : Fin (k+1)) (W : Word (k+1) q → ℝ)
    (b : ClassMap q) (v : Letters q → Letters q × ℝ)
    (hc : ∀ c, q * count (fun x => (b (x i),W x)) c = q^(k+1) * count v c)
    (t : Letters q) :
    IntegralLaw (B:=Word k q) (fun x : {x // b x = t} => sliceAt i W x.val) := by
  intro d
  have hh := hc (t,d)
  rw [pow_succ,mul_comm _ q,mul_assoc] at hh
  have he := Nat.eq_of_mul_eq_mul_left hq.pos hh
  have hcard : Fintype.card (Word k q) = q^k := by simp [Word,Letters]
  rw [hcard]
  refine ⟨count v (t,d),?_⟩
  rw [← he,count,← (splitWord i).sum_comp,Fintype.sum_prod_type]
  let A := univ.filter fun x => b x = t
  let f (x) := ∑ z, if sliceAt i W x z = d then 1 else (0:ℕ)
  have ha : ∀ x, x ∈ A ↔ b x = t := by simp [A]
  refine (sum_subtype A ha f).symm.trans ?_
  unfold A
  rw [sum_filter]
  refine sum_congr rfl fun x _ => ?_
  by_cases h : b x = t
  · simp [f,sliceAt,split_coord,h]
  · simp [split_coord,h]

theorem full_counts (hq : q.Prime) (i : Fin (k+1)) (W : Word (k+1) q → ℝ)
    (v : Letters q → ℝ)
    (hc : ∀ c, q * count W c = q^(k+1) * count v c) :
    IntegralLaw (sliceAt i W) := by
  intro d
  have hh := hc d
  rw [pow_succ,mul_comm _ q,mul_assoc] at hh
  have he := Nat.eq_of_mul_eq_mul_left hq.pos hh
  have hcard : Fintype.card (Word k q) = q^k := by simp [Word,Letters]
  rw [hcard]
  refine ⟨count v d,?_⟩
  rw [← he,count,← (splitWord i).sum_comp,Fintype.sum_prod_type]
  rfl

theorem find_active {W : Word (k+1) q → ℝ} (hw : ¬ Flat W) :
    ∃ i : Fin (k+1), ∃ a b z, sliceAt i W a z ≠ sliceAt i W b z := by
  by_contra! h
  have changeOne (i : Fin (k+1)) (x y : Word (k+1) q)
      (he : ∀ j, j ≠ i → x j = y j) : W x = W y := by
    obtain ⟨⟨a,z⟩,rfl⟩ := (splitWord i).surjective x
    obtain ⟨⟨b,w⟩,rfl⟩ := (splitWord i).surjective y
    have hz : z = w := by
      funext j
      simpa [splitWord] using he (i.succAbove j) (Fin.succAbove_ne _ _)
    subst w
    exact h i a b z
  apply hw
  intro x y
  let f := fun (s : Finset (Fin (k+1))) i => if i ∈ s then y i else x i
  have move (s : Finset (Fin (k+1))) : W x = W (f s) := by
    induction s using Finset.induction_on with
    | empty => simp [f]
    | @insert i s hi ih =>
      refine ih.trans (changeOne i _ _ ?_)
      intro j hj
      simp [f,hj]
  simpa [f] using move univ

theorem reduce_slice [NeZero q] (i : Fin (k+1)) (W : Word (k+1) q → ℝ)
    (flat : ∀ a, Flat (sliceAt i W a)) :
    ∃ u : Letters q → ℝ, ∀ x, W x = u (x i) := by
  refine ⟨fun a => sliceAt i W a (fun _ => 0),?_⟩
  intro x
  obtain ⟨⟨a,z⟩,rfl⟩ := (splitWord i).surjective x
  rw [split_coord]
  exact flat a _ _

end Indicios.Rigidity
end
#print axioms Indicios.Rigidity.split_eigen
#print axioms Indicios.Rigidity.insert_input
#print axioms Indicios.Rigidity.slice_counts
#print axioms Indicios.Rigidity.full_counts
#print axioms Indicios.Rigidity.find_active
#print axioms Indicios.Rigidity.reduce_slice

end

section


noncomputable section
namespace Indicios.Rigidity
open Finset Filter Topology
variable {q n : ℕ} {K S : Kernel q} {a : ℝ}

variable {k : ℕ} {b : ClassMap q} {l : ℝ}
def Proper (b : ClassMap q) := ∃ i j, b i ≠ b j

theorem prod_positive (hk : Admissible K) (x : Word k q) :
    PosLaw (prodK K k x) :=
  ⟨fun _ => prod_pos fun _ _ => hk.positive _ _, product_rows hk x⟩

theorem known_input (hk : Admissible K) (D : Diagonal K) (hb : Proper b)
    (hu : ∀ s, l < D.val s → Respects b (D.vec s))
    (i : Fin (k+1)) (W : Word (k+1) q → ℝ) (v : Letters q → Letters q × ℝ)
    (he : ∀ x, mv (prodK K (k+1)) W x = l * W x)
    (hc : ∀ c, q * count (fun x => (b (x i),W x)) c = q^(k+1) * count v c) :
    ∃ u : Letters q → ℝ, ∀ x, W x = u (x i) := by
  haveI : NeZero q := ⟨hk.prime.ne_zero⟩
  apply reduce_slice
  intro a
  let C := {x // b x = b a}
  haveI : Nonempty C := ⟨⟨a,rfl⟩⟩
  have hcard : Fintype.card C < q := by
    obtain ⟨x,y,hxy⟩ := hb
    obtain ⟨z,hz⟩ : ∃ z, b z ≠ b a := by
      by_contra! he'
      exact hxy ((he' x).trans (he' y).symm)
    simpa [C,Letters] using Fintype.card_subtype_lt (p:=fun i => b i=b a) hz
  have size : Fintype.card (Word k q) = q^k := by simp [Word,Letters]
  exact no_resonance hk.prime size (D.frame hk) (prod_positive hk)
    (split_eigen he i) (fun z : C => z.val) hcard
    (fun s hs x y => hu s hs (x.property.trans y.property.symm))
    (slice_counts hk.prime i W b v hc (b a)) ⟨a,rfl⟩

theorem first_input (hk : Admissible K) (D : Diagonal K)
    (hu : ∀ s, l < D.val s → Flat (D.vec s))
    (W : Word k q → ℝ) (v : Letters q → ℝ) (hv : ¬ Flat v)
    (he : ∀ x, mv (prodK K k) W x = l * W x)
    (hc : ∀ c, q * count W c = q^k * count v c) :
    ∃ (i : Fin k) (u : Letters q → ℝ), ∀ x, W x = u (x i) := by
  haveI : NeZero q := ⟨hk.prime.ne_zero⟩
  have hit (a : Letters q) : ∃ x, W x = v a := by
    by_contra! h
    have hh := hc (v a)
    have pos : 0 < count v (v a) :=
      sum_pos' (fun _ _ => Nat.zero_le _) ⟨a,mem_univ _,by simp⟩
    have hp := Nat.mul_pos (pow_pos hk.prime.pos k) pos
    have hz : count W (v a) = 0 := by simp [count,h]
    rw [hz,mul_zero] at hh
    exact hp.ne hh
  have hn : ¬Flat W := by
    intro fl
    apply hv
    intro x y
    obtain ⟨a,ha⟩ := hit x
    obtain ⟨b,hb'⟩ := hit y
    exact ha.symm.trans ((fl a b).trans hb')
  cases k with
  | zero =>
    exact (hn (fun x y => congrArg W (Subsingleton.elim x y))).elim
  | succ k =>
    obtain ⟨i,hi⟩ := find_active hn
    have size : Fintype.card (Word k q) = q^k := by simp [Word,Letters]
    exact ⟨i,reduce_slice i W (first_mode hk.prime size (D.frame hk)
      (prod_positive hk) (split_eigen he i) hu (full_counts hk.prime i W v hc) hi)⟩

theorem error_to_vector (r : Row q) (v : Letters q → ℝ)
    (e : Fin k ↪ Fin r.length) (g : Word k q → Letters q) :
    vectorError r v e (v ∘ g) = tableError r v e g := by
  unfold vectorError tableError mismatch
  congr 1
  refine sum_congr rfl fun x _ => ?_
  simp only [Function.comp_apply]
  split_ifs <;> first | rfl | tauto

theorem vector_to_site (r : Row q) (v u : Letters q → ℝ)
    (e : Fin k ↪ Fin r.length) (W : Word k q → ℝ)
    (i : Fin k) (h : ∀ x, W x = u (x i)) :
    AgreeError r (e i) u v = vectorError r v e W := by
  simp only [AgreeError,vectorError,h,pick]

theorem vector_pair (r : Row q) (v : Letters q → ℝ)
    (e : Fin k ↪ Fin r.length) (W : Word k q → ℝ)
    (i : Fin k) (b c : ClassMap q) :
    vectorError r (fun y => (c y,v y)) e (fun x => (b (x i),W x)) ≤
      AgreeError r (e i) b c + vectorError r v e W := by
  unfold AgreeError vectorError
  rw [← add_div,← sum_add_distrib]
  refine div_le_div_of_nonneg_right (sum_le_sum fun x _ => ?_) (by unfold scale; positivity)
  simp only [pick,Prod.mk.injEq]
  split_ifs <;> norm_num
  tauto

theorem tiny_table (hp : 1 ≤ (q:ℝ)) {L : ℕ} (hk : k ≤ L) :
    1/((q:ℝ)*(q:ℝ)^L) ≤ 1/((q:ℝ)*(q:ℝ)^k) :=
  one_div_le_one_div_of_le (by have := zero_lt_one.trans_le hp; positivity)
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hp hk) (by positivity))

variable {rows : ℕ → Row q} {G : Graph q} {σ : Equiv.Perm (Letters q)}

theorem paired_high (hk : Admissible K) (D : Diagonal K)
    (he : Tendsto (fun j => (rows j).cost K) atTop (𝓝 0))
    (hs : Tendsto (fun j => (rows j).kernel K) atTop (𝓝 S))
    (hG : Least rows G) (hc : Classes G σ b) (hb : Proper b)
    {v : Letters q → ℝ} (hl : l ≠ 0) (hv : ∀ i, |v i| ≤ 1/2)
    (hv' : ∀ i, mv S v i = l * v i)
    (hu : ∀ s, l < D.val s → Respects b (D.vec s)) :
    Respects b (v ∘ σ.symm) := by
  have hp : (0:ℝ) < q := by exact_mod_cast hk.prime.pos
  have hq : (1:ℝ) ≤ q := by exact_mod_cast hk.prime.pos
  obtain ⟨d,hd,H⟩ := hG.recognize
  obtain ⟨L,hh⟩ := limiting_tables hk he hs hl hv hv'
  let ε := 1/((q:ℝ)*(q:ℝ)^(L+1))
  have hε : 0 < ε := by unfold ε; positivity
  have hd' : 0 < min d (ε/2) := by positivity
  obtain ⟨m,⟨hm,⟨r,e,g,hr,hg,hm'⟩⟩,j,hj⟩ := hG.many.pick hd' (H.and (hh _ hd'))
  obtain ⟨k,p,i,W,hk',hi,hW,eq⟩ := insert_input hk j e (v ∘ g) hg
  have err : vectorError (rows m) v p W < min d (ε/2) := by
    rw [← error_to_vector] at hm'
    unfold vectorError
    simp_rw [eq]
    exact hm'
  have joint := vector_pair (rows m) v p W i b (b ∘ σ)
  rw [hi] at joint
  have cost := (hc.links.bound (rows m) j).trans_lt hj
  have hvv := joint.trans_lt (lt_of_lt_of_le (show _ < ε from by
      linarith only [(lt_min_iff.mp cost).2,(lt_min_iff.mp err).2])
    (tiny_table hq (Nat.succ_le_succ (hk'.trans hr))))
  obtain ⟨u,hu'⟩ := known_input hk D hb hu i W (fun y => ((b ∘ σ) y,v y)) hW
    (joint_counts hp _ _ _ _ hvv)
  rw [← vector_to_site _ _ _ _ _ i hu',hi] at err
  obtain ⟨h1,h2⟩ := hc.exactness u v
    (hm j (lt_min_iff.mp hj).1 u v (lt_min_iff.mp err).1)
  rwa [← h2]

end Indicios.Rigidity
end
#print axioms Indicios.Rigidity.known_input
#print axioms Indicios.Rigidity.first_input
#print axioms Indicios.Rigidity.paired_high

end

section

noncomputable section
namespace Indicios.Rigidity
open Finset Filter Topology
variable {q n : ℕ} {K S : Kernel q} {a : ℝ}
variable {rows : ℕ → Row q} {l : ℝ}

open scoped Classical

theorem recurring_threshold (rows : ℕ → Row q) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ m in atTop, ∀ j, ∀ H : Graph q,
      spill H (rows m) j < d → Recurs rows H := by
  have hf (H : Graph q) : ∃ d : ℝ, 0 < d ∧ ∀ᶠ m in atTop, ∀ j,
      spill H (rows m) j < d → Recurs rows H := by
    by_cases hh : Recurs rows H
    · exact ⟨1,zero_lt_one,Eventually.of_forall fun _ _ _ => hh⟩
    unfold Recurs at hh
    push_neg at hh
    obtain ⟨d,hd,N,hN⟩ := hh
    exact ⟨d,hd,eventually_atTop.mpr ⟨N,fun m hm j hj =>
      (not_lt_of_ge (hN m hm j) hj).elim⟩⟩
  choose d hd hu using hf
  obtain ⟨H,_,hm⟩ := exists_min_image univ d univ_nonempty
  refine ⟨d H,hd H,?_⟩
  filter_upwards [eventually_all.mpr hu] with m hM
  exact fun j A ha => hM A j (ha.trans_le (hm A (mem_univ _)))

theorem least_below {H : Graph q} (hH : Recurs rows H) :
    ∃ G, Least rows G ∧ G ⊆ H := by
  obtain ⟨G,⟨hg,hs⟩,hmin⟩ := Set.Finite.exists_minimal_wrt id
    {G | Recurs rows G ∧ G ⊆ H} (Set.toFinite _) ⟨H,hH,Set.Subset.rfl⟩
  exact ⟨G,⟨hg,fun A hA h => hmin A ⟨hA,h.trans hs⟩ h⟩,hs⟩

def Informative (rows : ℕ → Row q) : Prop :=
  ∃ (G : Graph q) (σ : Equiv.Perm (Letters q)) (b : ClassMap q),
    Least rows G ∧ Classes G σ b ∧ Proper b

theorem first_graph (hk : Admissible K) (D : Diagonal K)
    (he : Tendsto (fun j => (rows j).cost K) atTop (𝓝 0))
    (hs : Tendsto (fun j => (rows j).kernel K) atTop (𝓝 S))
    {v : Letters q → ℝ} (hl : l ≠ 0) (hv : ∀ i, |v i| ≤ 1/2)
    (hv' : ∀ i, mv S v i = l * v i) (hn : ¬ Flat v)
    (hu : ∀ s, l < D.val s → Flat (D.vec s)) : Informative rows := by
  have hp : (0:ℝ) < q := by exact_mod_cast hk.prime.pos
  have hq : (1:ℝ) ≤ q := by exact_mod_cast hk.prime.pos
  obtain ⟨L,hL⟩ := limiting_tables hk he hs hl hv hv'
  obtain ⟨d,hd,H⟩ := recurring_threshold rows
  let ε := 1/((q:ℝ)*(q:ℝ)^L)
  have hε : 0 < ε := by unfold ε; positivity
  obtain ⟨m,hm,k,e,g,he',hg,err⟩ := (H.and (hL (min d ε) (by positivity))).exists
  rw [← error_to_vector] at err
  have counts := joint_counts hp _ _ _ _
    ((lt_min_iff.mp err).2.trans_le (tiny_table hq he'))
  obtain ⟨i,u,hi⟩ := first_input hk D hu _ _ hn hg counts
  rw [← vector_to_site _ _ _ _ _ i hi] at err
  let A : Graph q := {z | u z.1 = v z.2}
  have eq : spill A (rows m) (e i) = AgreeError (rows m) (e i) u v := by
    simp only [spill,outside,A,Set.mem_setOf_eq,AgreeError]
  obtain ⟨G,hG,hle⟩ := least_below (hm (e i) A (eq.trans_lt (lt_min_iff.mp err).1))
  obtain ⟨σ,b,hc⟩ := classes_exist hp hG.many
  refine ⟨G,σ,b,hG,hc,?_⟩
  obtain ⟨hr,heq⟩ := hc.exactness u v (fun _ _ h => hle h)
  by_contra hi'
  unfold Proper at hi'
  push_neg at hi'
  apply hn
  intro x y
  have hy := hr (hi' (σ x) (σ y))
  simpa [heq] using hy

theorem choose_classes (hp : (0:ℝ) < q) (rows : ℕ → Row q) :
    ∃ (G : Graph q) (σ : Equiv.Perm (Letters q)) (b : ClassMap q),
      Least rows G ∧ Classes G σ b ∧ (Informative rows → Proper b) := by
  by_cases hi : Informative rows
  · obtain ⟨G,σ,b,hG,hc,hb⟩ := hi
    exact ⟨G,σ,b,hG,hc,fun _ => hb⟩
  obtain ⟨G,hG⟩ := least_exists rows
  obtain ⟨σ,b,hc⟩ := classes_exist hp hG.many
  exact ⟨G,σ,b,hG,hc,fun h => (hi h).elim⟩

theorem quotient_criterion (hk : Admissible K) (D : Diagonal K) :
    QuotientCriterion D := by
  have hp : (0:ℝ) < q := by exact_mod_cast hk.prime.pos
  intro a ha S hs E
  obtain ⟨rows,hfar,he,ht⟩ := hs
  obtain ⟨G,σ,b,hG,hc,important⟩ := choose_classes hp rows
  have hn := hc.not_injective ha hfar hG
  refine ⟨σ,b,hc.idem,hn,hc.quotient hk he ht hG,?_⟩
  intro j hu
  have hl : E.val j ≠ 0 := by
    obtain ⟨s,hs⟩ := some_missing D hn
    intro h
    exact hs (hu s (h.symm ▸ D.positive hk s))
  by_cases hb : Proper b
  · have h := paired_high hk D he ht hG hc hb hl (E.small j) (E.half_eigen j) hu
    intro x y hxy
    exact (div_left_inj' (by norm_num : (2:ℝ) ≠ 0)).mp (h hxy)
  have same (i k) : b i = b k := by by_contra hh; exact hb ⟨i,k,hh⟩
  have hf : Flat (fun i => E.vec j i / 2) := by
    by_contra h
    have strong (s) (h' : E.val j < D.val s) : Flat (D.vec s) :=
      fun x y => hu s h' (same x y)
    exact hb (important (first_graph hk D he ht hl (E.small j) (E.half_eigen j) h strong))
  intro x y _
  exact (div_left_inj' (by norm_num : (2:ℝ) ≠ 0)).mp (hf (σ.symm x) (σ.symm y))

theorem first_deficit (hk : Admissible K) : FirstDeficit K := by
  obtain ⟨D⟩ := diagonal_exists hk.symm
  exact first_deficit_of_quotients hk D (quotient_criterion hk D)

theorem stable (hk : Admissible K) : Stable K :=
  stable_of_first_deficit hk (first_deficit hk)

/-- The unchanged proposition from Indicios/Core.lean. -/
theorem solved : Indicios.Conjecture := by
  intro q K hk
  exact stable hk

end Indicios.Rigidity
end
#print axioms Indicios.Rigidity.first_graph
#print axioms Indicios.Rigidity.quotient_criterion
#print axioms Indicios.Rigidity.first_deficit
#print axioms Indicios.Rigidity.stable
#print axioms Indicios.Rigidity.solved

end

section


/- Validate the original statement in units per coordinate.
This is an external consumer of the proof, outside its import graph. -/

open Indicios

example : Indicios.Conjecture := Indicios.Rigidity.solved

theorem normalized_v6 {q : ℕ} (K : Fin q → Fin q → ℝ)
    (prime : q.Prime) (symm : ∀ i j, K i j = K j i)
    (positive : ∀ i j, 0 < K i j) (stochastic : ∀ i, ∑ j, K i j = 1)
    (definite : ∀ g : Fin q → ℝ, (∃ i, g i ≠ 0) →
      0 < ∑ i, ∑ j, g i * K i j * g j) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 0 < n → ∀ F : Equiv.Perm (Fin n → Fin q),
      ∃ (π : Equiv.Perm (Fin n)) (σ : Fin n → Equiv.Perm (Fin q)),
        c * (((∑ x : Fin n → Fin q, ∑ i,
          if F x i = σ i (x (π i)) then (0:ℝ) else 1) / (q:ℝ)^n) / n) ≤
        (KL (joint n K) (tensor (fun _ => baseLaw q)) -
          ∑ i, KL (marg (coded K F) i) (baseLaw q)) / n := by
  obtain ⟨c,hc,H⟩ := Rigidity.solved K ⟨prime,symm,positive,stochastic,definite⟩
  refine ⟨c,hc,?_⟩
  intro n hn F
  obtain ⟨π,σ,h⟩ := H n hn F
  refine ⟨π,σ,?_⟩
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right h (Nat.cast_nonneg _)

#print Indicios.Conjecture
#print Indicios.Stable
#check Indicios.Rigidity.first_deficit
#check Indicios.Rigidity.solved
#print axioms Indicios.Rigidity.first_deficit
#print axioms Indicios.Rigidity.solved
#print axioms normalized_v6

end
