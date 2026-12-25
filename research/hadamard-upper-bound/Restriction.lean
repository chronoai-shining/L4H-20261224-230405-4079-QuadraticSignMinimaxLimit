import Abstract
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace SignLimit
open Finset
noncomputable section
abbrev MatrixB (n : ℕ) := Fin n → Fin n → Bool
abbrev Spin (n : ℕ) := Fin n → Bool
def raw (n : ℕ) (a : MatrixB n) (x : Spin n) :=
  ∑ i : Fin n, ∑ j : Fin n, if i < j then
    quadraticSign (a i j) * quadraticSign (x i) * quadraticSign (x j) else (0:ℝ)
def M (n : ℕ) := game (quadraticSignScore n)
def cut {n : ℕ} (a : MatrixB (n+1)) : MatrixB n := fun i j => a i.castSucc j.castSucc

lemma expand {n : ℕ} (a : MatrixB (n+1)) (x : Spin n) (b : Bool) :
    raw (n+1) a (Fin.lastCases b x) =
    raw n (cut a) x + (∑ i : Fin n, quadraticSign (a i.castSucc (Fin.last n)) *
        quadraticSign (x i)) * quadraticSign b := by
  unfold raw cut
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.sum_univ_castSucc, Fin.lastCases_castSucc, Fin.lastCases_last,
    Fin.castSucc_lt_castSucc_iff, Fin.castSucc_lt_last, ite_true,
    not_lt.mpr (Fin.le_last _), ite_false, sum_const_zero, add_zero,
    sum_add_distrib, sum_mul]


lemma mono : Monotone M := by
  apply monotone_nat_of_le_succ
  intro n
  refine comparison (quadraticSignScore n) (quadraticSignScore (n+1))
    cut (fun x => Fin.lastCases true x) (fun x => Fin.lastCases false x) ?_
  intro a x
  change |raw n (cut a) x| ≤ max |raw (n+1) a (Fin.lastCases true x)|
    |raw (n+1) a (Fin.lastCases false x)|
  rw [expand, expand, show quadraticSign true = 1 by rfl,
    show quadraticSign false = -1 by rfl, mul_one, mul_neg_one]
  exact midpoint _ _
end
end SignLimit
