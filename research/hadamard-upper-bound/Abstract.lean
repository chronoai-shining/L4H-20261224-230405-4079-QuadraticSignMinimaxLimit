import Target
import Mathlib.Tactic.Linarith
namespace SignLimit
open Finset
noncomputable section
variable {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [Nonempty A] [Nonempty B] [Nonempty C] [Nonempty D]
def game (s : A → B → ℝ) : ℝ :=
  univ.inf' univ_nonempty (fun a => univ.sup' univ_nonempty (s a))

lemma comparison (s : A → B → ℝ) (t : C → D → ℝ) (r : C → A)
    (p q : B → D)
    (h : ∀ a b, s (r a) b ≤ max (t a (p b)) (t a (q b))) :
    game s ≤ game t := by
  unfold game
  refine le_inf' _ _ fun a _ => ?_
  refine le_trans (inf'_le (fun i => univ.sup' univ_nonempty (s i)) (mem_univ (r a))) ?_
  refine sup'_le _ _ fun b _ => le_trans (h a b) ?_
  exact max_le (le_sup' (t a) (mem_univ (p b))) (le_sup' (t a) (mem_univ (q b)))

lemma positive (s : A → B → ℝ) (h : ∀ a b, 0 ≤ s a b) : 0 ≤ game s := by
  unfold game
  refine le_inf' _ _ fun a _ => ?_
  obtain ⟨b⟩ := ‹Nonempty B›
  exact le_trans (h a b) (le_sup' (s a) (mem_univ b))

lemma midpoint (x y : ℝ) : |x| ≤ max |x+y| |x + -y| := by
  have h := abs_le.mp (le_max_left |x+y| |x + -y|)
  have g := abs_le.mp (le_max_right |x+y| |x + -y|)
  rw [abs_le]
  constructor <;> linarith
end
end SignLimit
