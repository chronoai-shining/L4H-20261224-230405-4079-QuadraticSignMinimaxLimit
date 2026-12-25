import Mathlib
import Target

open Finset Matrix
open scoped BigOperators

namespace SignMinimax

private theorem sign_sq (b : Bool) : quadraticSign b ^ 2 = 1 := by
  cases b <;> norm_num [quadraticSign]

private theorem score_twice {n : ℕ} (a : Fin n → Fin n → Bool) (x : Fin n → Bool)
    (symmetric : ∀ i j, a i j = a j i) (diagonal : ∑ i, quadraticSign (a i i) = 0) :
    2 * quadraticSignScore n a x =
      |(fun i => quadraticSign (x i)) ⬝ᵥ
        ((fun i j => quadraticSign (a i j)) : Matrix (Fin n) (Fin n) ℝ) *ᵥ (fun i => quadraticSign (x i))| := by
  let term i j := quadraticSign (a i j) * quadraticSign (x i) * quadraticSign (x j)
  let upper i j := if i < j then term i j else 0
  let lower i j := if j < i then term i j else 0
  let diag i j := if i = j then quadraticSign (a i i) else 0
  have mirror (i j : Fin n) : term j i = term i j := by
    unfold term
    rw [symmetric j i]
    ring
  have entries (i j : Fin n) : term i j = upper i j + lower i j + diag i j := by
    rcases lt_trichotomy i j with ij | eq | ji
    · simp [upper,lower,diag,ij,ij.ne,ij.not_gt]
    · subst j
      have unit : quadraticSign (x i) * quadraticSign (x i) = 1 := by
        rw [← pow_two, sign_sq]
      simp [upper,lower,diag,term,mul_assoc,unit]
    · simp [upper,lower,diag,ji,ji.ne.symm,ji.not_gt]
  have flip : (∑ i, ∑ j, lower i j) = ∑ i, ∑ j, upper i j := by
    rw [sum_comm]
    simp only [lower,upper,mirror]
  have trace : (∑ i, ∑ j, diag i j) = 0 := by
    simp [diag,diagonal]
  have total : (∑ i, ∑ j, term i j) = 2 * (∑ i, ∑ j, upper i j) := by
    simp only [entries,sum_add_distrib,trace,flip,add_zero]
    ring
  let v (i : Fin n) := quadraticSign (x i)
  let H : Matrix (Fin n) (Fin n) ℝ := fun i j => quadraticSign (a i j)
  have raw : v ⬝ᵥ (H *ᵥ v) = ∑ i, ∑ j, term i j := by
    calc
      _ = ∑ j, ∑ i, v i * H i j * v j := Matrix.dot_mulVec_eq_sum_sum v H v
      _ = _ := by
        rw [sum_comm]
        apply sum_congr rfl
        intro i _
        apply sum_congr rfl
        intro j _
        dsimp [term, v, H]
        ring
  change 2 * |∑ i, ∑ j, upper i j| = |v ⬝ᵥ (H *ᵥ v)|
  rw [raw,total,abs_mul,abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]

theorem half_bound_of_orthogonal_signing {n : ℕ} (positive : 0 < n)
    (a : Fin n → Fin n → Bool) (symmetric : ∀ i j, a i j = a j i)
    (trace : ∑ i, quadraticSign (a i i) = 0)
    (orthogonal : let H : Matrix (Fin n) (Fin n) ℝ := fun i j => quadraticSign (a i j)
      Hᵀ * H = (n : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)) :
    normalizedSignMinimum n ≤ 1 / 2 := by
  classical
  let H : Matrix (Fin n) (Fin n) ℝ := fun i j => quadraticSign (a i j)
  have npos : (0 : ℝ) < n := by exact_mod_cast positive
  have scale_pos : 0 < (n : ℝ) * Real.sqrt n := mul_pos npos (Real.sqrt_pos.mpr npos)
  unfold normalizedSignMinimum
  apply (div_le_iff₀ scale_pos).mpr
  refine (inf'_le _ (mem_univ a)).trans (sup'_le _ _ ?_)
  intro x _
  let v (i : Fin n) := quadraticSign (x i)
  let y := H *ᵥ v
  have norm_v : (∑ i, v i ^ 2) = (n : ℝ) := by simp [v,sign_sq]
  have norm_y : (∑ i, y i ^ 2) = (n : ℝ) * n := by
    calc
      _ = y ⬝ᵥ y := by simp only [dotProduct,pow_two]
      _ = v ⬝ᵥ (Hᵀ *ᵥ y) := (Matrix.dotProduct_transpose_mulVec H v y).symm
      _ = (n : ℝ) * n := by
        change v ⬝ᵥ (Hᵀ *ᵥ (H *ᵥ v)) = _
        rw [Matrix.mulVec_mulVec,orthogonal,Matrix.smul_mulVec,Matrix.one_mulVec]
        simp only [dotProduct,Pi.smul_apply,smul_eq_mul]
        have point (i : Fin n) : v i * ((n : ℝ) * v i) = (n : ℝ) * (v i)^2 := by ring
        simp_rw [point,← mul_sum,norm_v]
  have cs := sum_mul_sq_le_sq_mul_sq univ v y
  change (v ⬝ᵥ y)^2 ≤ _ at cs
  rw [norm_v,norm_y] at cs
  have sq_bound : |v ⬝ᵥ y| ^ 2 ≤ ((n : ℝ) * Real.sqrt n)^2 := by
    rw [sq_abs, mul_pow, Real.sq_sqrt npos.le]
    convert cs using 1
    ring
  have bound := (sq_le_sq₀ (abs_nonneg (v ⬝ᵥ y)) scale_pos.le).mp sq_bound
  have equal := score_twice a x symmetric trace
  change 2 * quadraticSignScore n a x = |v ⬝ᵥ y| at equal
  linarith only [bound,equal]

end SignMinimax

#print axioms SignMinimax.half_bound_of_orthogonal_signing
