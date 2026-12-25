import SignMinimaxHadamard

open Finset Matrix
open scoped BigOperators

namespace SignMinimax

private def intSign (b : Bool) : ℤ := if b then 1 else -1

private theorem cast_sign (b : Bool) : ((intSign b : ℤ) : ℝ) = quadraticSign b := by
  cases b <;> norm_num [intSign,quadraticSign]

private def orderTwo (i j : Fin 2) : Bool := ![![true,true],![true,false]] i j

private def orderTwelve (i j : Fin 12) : Bool :=
  (![
    ![true, true, true, true, true, true, false, true, true, true, true, true],
    ![true, true, true, false, false, true, true, false, true, false, false, true],
    ![true, true, true, true, false, false, true, true, false, true, false, false],
    ![true, false, true, true, true, false, true, false, true, false, true, false],
    ![true, false, false, true, true, true, true, false, false, true, false, true],
    ![true, true, false, false, true, true, true, true, false, false, true, false],
    ![false, true, true, true, true, true, false, false, false, false, false, false],
    ![true, false, true, false, false, true, false, false, false, true, true, false],
    ![true, true, false, true, false, false, false, false, false, false, true, true],
    ![true, false, true, false, true, false, false, true, false, false, false, true],
    ![true, false, false, true, false, true, false, true, true, false, false, false],
    ![true, true, false, false, true, false, false, false, true, true, false, false]
  ] : Fin 12 → Fin 12 → Bool) i j

structure Good {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι → ι → Bool) : Prop where
  symmetric : ∀ i j, a i j = a j i
  trace : ∑ i, quadraticSign (a i i) = 0
  gram : ∀ i j, ∑ k, quadraticSign (a k i) * quadraticSign (a k j) =
    if i = j then (Fintype.card ι : ℝ) else 0

private theorem of_integer_certificate {n : ℕ} (a : Fin n → Fin n → Bool)
    (sym : ∀ i j, a i j = a j i) (trace : ∑ i, intSign (a i i) = 0)
    (gram : ∀ i j, ∑ k, intSign (a k i) * intSign (a k j) = if i = j then (n : ℤ) else 0) :
    Good a := by
  refine ⟨sym, ?_, ?_⟩
  · have cast := congrArg (fun z : ℤ => (z : ℝ)) trace
    simpa only [Int.cast_sum,cast_sign,Int.cast_zero] using cast
  · intro i j
    have cast := congrArg (fun z : ℤ => (z : ℝ)) (gram i j)
    by_cases e : i = j <;> simpa [e,cast_sign] using cast

private theorem orderTwo_good : Good orderTwo := by
  exact of_integer_certificate orderTwo (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem orderTwelve_good : Good orderTwelve := by
  exact of_integer_certificate orderTwelve (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem half_of_good {n : ℕ} (hn : 0 < n) (a : Fin n → Fin n → Bool) (good : Good a) :
    normalizedSignMinimum n ≤ 1 / 2 := by
  apply half_bound_of_orthogonal_signing hn a good.symmetric good.trace
  ext i j
  change (∑ k, quadraticSign (a k i) * quadraticSign (a k j)) = _
  simpa [Matrix.one_apply] using good.gram i j

theorem half_at_twelve : normalizedSignMinimum 12 ≤ 1 / 2 :=
  half_of_good (by decide) orderTwelve orderTwelve_good

private theorem product_sign (a b : Bool) :
    quadraticSign (a == b) = quadraticSign a * quadraticSign b := by
  cases a <;> cases b <;> norm_num [quadraticSign]

private theorem product_good {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {a : α → α → Bool} {b : β → β → Bool} (ha : Good a) (hb : Good b) :
    Good (fun i j : α × β => a i.1 j.1 == b i.2 j.2) := by
  refine ⟨fun i j => by rw [ha.symmetric i.1 j.1,hb.symmetric i.2 j.2], ?_, ?_⟩
  · simp only [product_sign, Fintype.sum_prod_type]
    simp_rw [← mul_sum, hb.trace, mul_zero, sum_const_zero]
  · intro i j
    simp only [product_sign, Fintype.sum_prod_type]
    calc
      _ = ∑ x, ∑ y, (quadraticSign (a x i.1) * quadraticSign (a x j.1)) *
          (quadraticSign (b y i.2) * quadraticSign (b y j.2)) := by simp_rw [mul_mul_mul_comm]
      _ = (∑ x, quadraticSign (a x i.1) * quadraticSign (a x j.1)) *
          (∑ y, quadraticSign (b y i.2) * quadraticSign (b y j.2)) := by
        rw [sum_mul]
        simp_rw [mul_sum]
      _ = _ := by
        rw [ha.gram, hb.gram, Fintype.card_prod, Nat.cast_mul]
        by_cases e : i.1 = j.1 <;> by_cases f : i.2 = j.2 <;> simp [Prod.ext_iff, e, f]

private theorem pullback_good {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) {a : β → β → Bool} (h : Good a) : Good (fun i j => a (e i) (e j)) := by
  refine ⟨fun i j => h.symmetric _ _, ?_, ?_⟩
  · rw [Equiv.sum_comp e (fun i => quadraticSign (a i i)), h.trace]
  · intro i j
    rw [Equiv.sum_comp e (fun k => quadraticSign (a k (e i)) * quadraticSign (a k (e j))), h.gram]
    simp [e.injective.eq_iff, Fintype.card_congr e]

private theorem product_finite {m n : ℕ} {a : Fin m → Fin m → Bool} {b : Fin n → Fin n → Bool}
    (ha : Good a) (hb : Good b) : ∃ c : Fin (m*n) → Fin (m*n) → Bool, Good c :=
  ⟨_, pullback_good finProdFinEquiv.symm (product_good ha hb)⟩

private theorem good_two_power (a : ℕ) : ∃ H : Fin (2^(a+1)) → Fin (2^(a+1)) → Bool, Good H := by
  induction a with
  | zero => exact ⟨orderTwo,orderTwo_good⟩
  | succ a ih =>
    obtain ⟨H, hH⟩ := ih
    rw [pow_succ]
    exact product_finite hH orderTwo_good

private theorem good_dense_order (a b : ℕ) :
    ∃ H : Fin (2^(a+1)*12^b) → Fin (2^(a+1)*12^b) → Bool, Good H := by
  induction b with
  | zero =>
    have eq : 2^(a+1)*12^0 = 2^(a+1) := by simp
    rw [eq]
    exact good_two_power a
  | succ b ih =>
    obtain ⟨H,hH⟩ := ih
    have eq : 2^(a+1)*12^(b+1) = (2^(a+1)*12^b)*12 := by
      rw [pow_succ 12 b, Nat.mul_assoc]
    rw [eq]
    exact product_finite hH orderTwelve_good

theorem half_bound_at_dense_orders (a b : ℕ) :
    normalizedSignMinimum (2^(a+1)*12^b) ≤ 1 / 2 := by
  obtain ⟨H,h⟩ := good_dense_order a b
  exact half_of_good (by positivity) H h

end SignMinimax

#print axioms SignMinimax.half_at_twelve

#print axioms SignMinimax.half_bound_at_dense_orders
