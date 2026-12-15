import AuditV6

noncomputable section
namespace V6Audit
open Finset

variable {q : ℕ} (a b : Fin q) (L : Fin q → Fin q → ℝ)

/-- Conditional transposition on the second letter. -/
def twinMap (x : W 2 q) : W 2 q :=
  fun i => if i = 0 then x 0 else
    if x 0 = a then Equiv.swap a b (x 1) else x 1

theorem twin_involutive : Function.Involutive (twinMap a b) := by
  intro x
  funext i
  fin_cases i
  · simp [twinMap]
  · by_cases h : x 0 = a <;> simp [twinMap, h]

def twinPerm : Equiv.Perm (W 2 q) :=
  Function.Involutive.toPerm (twinMap a b) (twin_involutive a b)

theorem twin_zero (x : W 2 q) : twinPerm a b x 0 = x 0 := by
  change twinMap a b x 0 = _
  simp [twinMap]

theorem twin_one (x : W 2 q) :
    twinPerm a b x 1 = if x 0 = a then Equiv.swap a b (x 1) else x 1 := by
  change twinMap a b x 1 = _
  simp [twinMap]

theorem twin_product (hr : ∀ t, L a t = L b t) (hc : ∀ t, L t a = L t b)
    (x y : W 2 q) :
    (∏ i, L (twinPerm a b x i) (twinPerm a b y i)) = ∏ i, L (x i) (y i) := by
  have rr (t : Fin q) : L (twinPerm a b x 1) t = L (x 1) t := by
    rw [twin_one]
    by_cases h : x 0 = a
    · rw [if_pos h, Equiv.swap_apply_def]
      split
      · next h1 => rw [h1, hr]
      · split
        · next h1 => rw [h1, hr]
        · rfl
    · rw [if_neg h]
  have cc (t : Fin q) : L t (twinPerm a b y 1) = L t (y 1) := by
    rw [twin_one]
    by_cases h : y 0 = a
    · rw [if_pos h, Equiv.swap_apply_def]
      split
      · next h1 => rw [h1, hc]
      · split
        · next h1 => rw [h1, hc]
        · rfl
    · rw [if_neg h]
  rw [Fin.prod_univ_two, Fin.prod_univ_two, twin_zero, twin_zero, rr, cc]

private theorem twin_error (hab : a ≠ b) (s : Change 2 q) :
    ∃ x : W 2 q, twinPerm a b x 1 ≠ s.2 1 (x (s.1 1)) := by
  by_contra! h
  have h₀ := h (fun _ => a)
  rw [twin_one, if_pos rfl, Equiv.swap_apply_left] at h₀
  have hi : s.1 1 = 0 ∨ s.1 1 = 1 := by
    have hh : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
    exact hh _
  rcases hi with e | e
  · have h₁ := h (fun i => if i = 0 then a else b)
    simp [twin_one, e] at h₁
    exact hab (h₁.trans h₀.symm)
  · have h₁ := h (fun i => if i = 0 then b else a)
    simp [twin_one, e, Ne.symm hab] at h₁
    exact hab (h₁.trans h₀.symm)

theorem twin_distance_pos (hab : a ≠ b) : 0 < distance (twinPerm a b) := by
  have hq : (0 : ℝ) < q := by exact_mod_cast (Nat.zero_le a.val).trans_lt a.isLt
  unfold distance
  apply (lt_inf'_iff _).mpr
  intro s _
  unfold errorFor
  apply div_pos _ (by norm_num)
  apply div_pos _ (pow_pos hq _)
  apply sum_pos'
  · intro x _
    apply sum_nonneg
    intro i _
    split <;> norm_num
  · obtain ⟨x,hx⟩ := twin_error a b hab s
    refine ⟨x, mem_univ _, sum_pos' ?_ ?_⟩
    · intro i _
      split <;> norm_num
    · exact ⟨1, mem_univ _, by rw [if_neg hx]; norm_num⟩

theorem twin_pairMass (hr : ∀ t, L a t = L b t) (hc : ∀ t, L t a = L t b)
    (i : Fin 2) (c d : Fin q) :
    pairMass L (twinPerm a b) i c d = pairMass L (Equiv.refl (W 2 q)) i c d := by
  let e := twinPerm a b
  unfold pairMass
  symm
  rw [← Equiv.sum_comp e]
  refine sum_congr rfl fun x _ => ?_
  rw [← Equiv.sum_comp e]
  refine sum_congr rfl fun y _ => ?_
  simp only [Equiv.refl_apply, e, mass, twin_product a b L hr hc]

theorem twin_delta_eq (hr : ∀ t, L a t = L b t) (hc : ∀ t, L t a = L t b) :
    delta L (twinPerm a b) = delta L (Equiv.refl (W 2 q)) := by
  unfold delta
  simp only [twin_pairMass a b L hr hc]


private def twinBundle : (W 2 q × W 2 q) ≃ ((Fin q × Fin q) × (Fin q × Fin q)) where
  toFun z := ((z.1 0, z.2 0), (z.1 1, z.2 1))
  invFun z := ((fun i => if i = 0 then z.1.1 else z.2.1),
               (fun i => if i = 0 then z.1.2 else z.2.2))
  left_inv z := by
    apply Prod.ext <;> funext i <;> fin_cases i <;> rfl
  right_inv _ := rfl

private theorem twin_sum (f : (Fin q × Fin q) → (Fin q × Fin q) → ℝ) :
    (∑ x : W 2 q, ∑ y : W 2 q, f (x 0, y 0) (x 1, y 1)) = ∑ u, ∑ v, f u v := by
  have h := Equiv.sum_comp (twinBundle (q := q)) (fun z => f z.1 z.2)
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at h
  exact h

private def twinProb (u : Fin q × Fin q) := L u.1 u.2 / (q : ℝ)

private theorem twin_indep (x y : W 2 q) :
    mass L x y = twinProb L (x 0, y 0) * twinProb L (x 1, y 1) := by
  rw [mass, Fin.prod_univ_two, twinProb, twinProb, div_mul_div_comm, pow_two]

private theorem twin_marginal (ht : ∑ u, twinProb L u = 1)
    (i : Fin 2) (c d : Fin q) :
    pairMass L (Equiv.refl (W 2 q)) i c d = twinProb L (c,d) := by
  unfold pairMass
  simp only [Equiv.refl_apply, twin_indep]
  fin_cases i
  · have h := twin_sum (fun u v => if u = (c,d) then twinProb L u * twinProb L v else 0)
    refine h.trans ?_
    rw [sum_comm]
    simp [← mul_sum, ht]
  · have h := twin_sum (fun u v => if v = (c,d) then twinProb L u * twinProb L v else 0)
    refine h.trans ?_
    simp [← sum_mul, ht]

private theorem twin_log (u v t : ℝ) :
    u*v*Real.log (u*v/t^2) =
      (u*Real.log (u/t))*v + u*(v*Real.log (v/t)) := by
  by_cases hu : u = 0
  · simp [hu]
  by_cases hv : v = 0
  · simp [hv]
  by_cases ht : t = 0
  · simp [ht]
  rw [pow_two, ← div_mul_div_comm, Real.log_mul (div_ne_zero hu ht) (div_ne_zero hv ht)]
  ring

/-- A product law has zero information loss, including when some entries vanish. -/
theorem delta_two_identity (hq : 0 < q) (ht : ∑ i, ∑ j, L i j = (q : ℝ)) :
    delta L (Equiv.refl (W 2 q)) = 0 := by
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have h : ∑ u, twinProb L u = 1 := by
    rw [Fintype.sum_prod_type]
    simp only [twinProb, ← sum_div, ht, div_self hq']
  let t := (1 / (q : ℝ))^2
  let f := fun u => twinProb L u * Real.log (twinProb L u / t)
  have hwhole :
      (∑ x : W 2 q, ∑ y, mass L x y * Real.log (mass L x y / t^2)) =
        (∑ u, f u) + ∑ u, f u := by
    simp only [twin_indep, twin_log]
    refine (twin_sum (fun u v => f u * twinProb L v + twinProb L u * f v)).trans ?_
    simp only [sum_add_distrib, ← mul_sum, ← sum_mul, h, mul_one, one_mul]
  unfold delta
  rw [hwhole, Fin.sum_univ_two]
  simp only [twin_marginal L h, Fintype.sum_prod_type, f, t, sub_self, zero_div]

theorem twin_delta_zero (hr : ∀ t, L a t = L b t) (hc : ∀ t, L t a = L t b)
    (hs : ∀ i, ∑ j, L i j = 1) : delta L (twinPerm a b) = 0 := by
  rw [twin_delta_eq a b L hr hc]
  apply delta_two_identity L ((Nat.zero_le a.val).trans_lt a.isLt)
  simp [hs]

theorem twin_counterexample (hab : a ≠ b)
    (hr : ∀ t, L a t = L b t) (hc : ∀ t, L t a = L t b)
    (hs : ∀ i, ∑ j, L i j = 1) :
    ∃ F : Equiv.Perm (W 2 q), 0 < distance F ∧ delta L F = 0 ∧
      ∀ x y, (∏ i, L (F x i) (F y i)) = ∏ i, L (x i) (y i) :=
  ⟨twinPerm a b, twin_distance_pos a b hab,
    twin_delta_zero a b L hr hc hs, twin_product a b L hr hc⟩

#print axioms twin_counterexample

end V6Audit
end
