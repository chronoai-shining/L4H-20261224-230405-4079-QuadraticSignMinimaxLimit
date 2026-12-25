import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
import Mathlib.Tactic

namespace SignMinimax

theorem irrational_log_ratio : Irrational (Real.log 12 / Real.log 2) := by
  rw [irrational_iff_ne_rational]
  intro a b hb h
  wlog hbpos : 0 < b generalizing a b
  · have hneg : 0 < -b := by omega
    exact this (-a) (-b) (by omega) (by simpa only [Int.cast_neg, neg_div_neg_eq] using h) hneg
  have log2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have log12 : 0 < Real.log 12 := Real.log_pos (by norm_num)
  have br : 0 < (b : ℝ) := by exact_mod_cast hbpos
  have hmul : Real.log 12 * (b : ℝ) = (a : ℝ) * Real.log 2 := by
    have g := (div_eq_div_iff log2.ne' br.ne').mp h
    linarith
  have ha : 0 < a := by
    by_contra! hn
    have ar : (a : ℝ) ≤ 0 := by exact_mod_cast hn
    have hright := mul_nonpos_of_nonpos_of_nonneg ar log2.le
    have hleft := mul_pos log12 br
    linarith
  have eq : (12 : ℝ) ^ b.toNat = (2 : ℝ) ^ a.toNat := by
    apply Real.log_injOn_pos
    · change 0 < (12 : ℝ) ^ b.toNat
      positivity
    · change 0 < (2 : ℝ) ^ a.toNat
      positivity
    have bcast : (b.toNat : ℝ) = (b : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hbpos.le
    have acast : (a.toNat : ℝ) = (a : ℝ) := by exact_mod_cast Int.toNat_of_nonneg ha.le
    rw [Real.log_pow, Real.log_pow]
    rw [bcast, acast]
    linarith
  have en : (12 : ℕ) ^ b.toNat = (2 : ℕ) ^ a.toNat := by exact_mod_cast eq
  have hbNat : b.toNat ≠ 0 := by omega
  have left : 3 ∣ (12 : ℕ) ^ b.toNat := dvd_pow (by norm_num) hbNat
  rw [en] at left
  exact (by decide : ¬ (3 : ℕ) ∣ 2) ((by decide : Nat.Prime 3).dvd_of_dvd_pow left)

private def integerCombinations (a b : ℝ) : AddSubgroup ℝ where
  carrier := {x | ∃ u v : ℤ, x = (u : ℝ) * a + (v : ℝ) * b}
  zero_mem' := ⟨0, 0, by simp⟩
  add_mem' := by
    rintro x y ⟨i,j,rfl⟩ ⟨u,v,rfl⟩
    exact ⟨i+u,j+v,by push_cast; ring⟩
  neg_mem' := by
    rintro x ⟨i,j,rfl⟩
    exact ⟨-i,-j,by push_cast; ring⟩

private theorem small_step {a b ε : ℝ} (h : Irrational (b/a)) (hε : 0 < ε) :
    ∃ u v : ℤ, 0 < (u : ℝ)*a+(v : ℝ)*b ∧ (u : ℝ)*a+(v : ℝ)*b < ε := by
  have hd : Dense (AddSubgroup.closure ({b,a} : Set ℝ) : Set ℝ) :=
    dense_addSubgroupClosure_pair_iff.mpr h
  have hs : AddSubgroup.closure ({b,a} : Set ℝ) ≤ integerCombinations a b := by
    apply (AddSubgroup.closure_le (integerCombinations a b)).mpr
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl|rfl
    · exact ⟨0,1,by simp⟩
    · exact ⟨1,0,by simp⟩
  obtain ⟨x, hx, hxg⟩ := hd.inter_open_nonempty (Set.Ioo 0 ε) isOpen_Ioo
    (Set.nonempty_Ioo.mpr hε)
  obtain ⟨u,v,rfl⟩ := hs hxg
  exact ⟨u,v,hx.1,hx.2⟩

private theorem offset_nonnegative (m j u : ℤ) (hj : 0 ≤ j) (hjm : j ≤ m) :
    0 ≤ m * (u.natAbs : ℤ) + j*u := by
  have h₁ : -(u.natAbs : ℤ) ≤ u := by omega
  have h₂ := mul_le_mul_of_nonneg_left h₁ hj
  have h₃ := mul_le_mul_of_nonneg_right hjm (by omega : (0 : ℤ) ≤ (u.natAbs : ℤ))
  linarith

private theorem log_semigroup_dense_tail {a b ε : ℝ} (ha : 0 < a)
    (hirr : Irrational (b/a)) (hε : 0 < ε) :
    ∃ lower : ℝ, ∀ t ≥ lower, ∃ i j : ℕ,
      t ≤ (i : ℝ)*a+(j : ℝ)*b ∧ (i : ℝ)*a+(j : ℝ)*b < t+ε := by
  obtain ⟨u,v,hd,hde⟩ := small_step hirr hε
  let delta := (u : ℝ)*a+(v : ℝ)*b
  change 0 < delta at hd
  change delta < ε at hde
  let m : ℤ := ⌈a/delta⌉
  let A : ℤ := m*(u.natAbs : ℤ)
  let B : ℤ := m*(v.natAbs : ℤ)
  let lower : ℝ := (A : ℝ)*a+(B : ℝ)*b
  refine ⟨lower, ?_⟩
  intro t ht
  let i : ℤ := ⌊(t-lower)/a⌋
  have hi : 0 ≤ i := Int.floor_nonneg.mpr (div_nonneg (sub_nonneg.mpr ht) ha.le)
  have hfloor := Int.floor_le ((t-lower)/a)
  have hfloor' := Int.lt_floor_add_one ((t-lower)/a)
  change (i : ℝ) ≤ _ at hfloor
  change _ < (i : ℝ)+1 at hfloor'
  have low := (le_div_iff₀ ha).mp hfloor
  have up := (div_lt_iff₀ ha).mp hfloor'
  let rem := t-lower-(i : ℝ)*a
  have hr : 0 ≤ rem := by dsimp [rem]; linarith
  have hra : rem < a := by dsimp [rem]; linarith
  let j : ℤ := ⌈rem/delta⌉
  have hj : 0 ≤ j := Int.ceil_nonneg (div_nonneg hr hd.le)
  have hjm : j ≤ m := by
    exact Int.ceil_mono (div_le_div_of_nonneg_right hra.le hd.le)
  have mid1 := (div_le_iff₀ hd).mp (Int.le_ceil (rem/delta))
  have mid2 := (lt_div_iff₀ hd).mp
    (show (j : ℝ)-1 < rem/delta by linarith [Int.ceil_lt_add_one (rem/delta)])
  let c := A+i+j*u
  let d := B+j*v
  have hc : 0 ≤ c := by
    dsimp [c,A]
    linarith [offset_nonnegative m j u hj hjm]
  have hd' : 0 ≤ d := offset_nonnegative m j v hj hjm
  have ccast : (c.toNat : ℝ) = (c : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hc
  have dcast : (d.toNat : ℝ) = (d : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hd'
  have he : (c : ℝ)*a+(d : ℝ)*b = lower+(i : ℝ)*a+(j : ℝ)*delta := by
    dsimp [c,d,lower,delta]
    push_cast
    ring
  refine ⟨c.toNat,d.toNat,?_⟩
  rw [ccast,dcast,he]
  change rem ≤ (j : ℝ)*delta at mid1
  change ((j : ℝ)-1)*delta < rem at mid2
  dsimp [rem] at mid1 mid2
  constructor <;> linarith

theorem hadamard_orders_dense_tail {r : ℝ} (hr : 1 < r) :
    ∃ lower : ℝ, ∀ x ≥ lower, ∃ a b : ℕ,
      x ≤ (2 : ℝ)^(a+1)*12^b ∧ (2 : ℝ)^(a+1)*12^b < r*x := by
  obtain ⟨L,hL⟩ := log_semigroup_dense_tail (Real.log_pos (by norm_num : (1 : ℝ) < 2))
    irrational_log_ratio (Real.log_pos hr)
  refine ⟨2 * Real.exp L, ?_⟩
  intro x hx
  have hxpos : 0 < x := lt_of_lt_of_le (by positivity) hx
  have hh : L ≤ Real.log (x/2) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    linarith
  obtain ⟨a,b,hl,hu⟩ := hL _ hh
  have productPos : 0 < (2 : ℝ)^a * 12^b := by positivity
  have logProduct : Real.log ((2 : ℝ)^a * 12^b) =
      (a : ℝ)*Real.log 2+(b : ℝ)*Real.log 12 := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  rw [← logProduct] at hl hu
  have lower := Real.strictMonoOn_log.le_iff_le
    (show x/2 ∈ Set.Ioi (0 : ℝ) by exact div_pos hxpos (by norm_num))
    (show (2 : ℝ)^a * 12^b ∈ Set.Ioi (0 : ℝ) from productPos) |>.mp hl
  have hu' : Real.log ((2 : ℝ)^a * 12^b) < Real.log (x/2*r) := by
    rw [Real.log_mul (by positivity) (by linarith : r ≠ 0)]
    exact hu
  have upper := Real.strictMonoOn_log.lt_iff_lt
    (show (2 : ℝ)^a * 12^b ∈ Set.Ioi (0 : ℝ) from productPos)
    (show x/2*r ∈ Set.Ioi (0 : ℝ) by change 0 < x/2*r; positivity) |>.mp hu'
  refine ⟨a,b,?_⟩
  rw [pow_succ]
  constructor <;> nlinarith

end SignMinimax

#print axioms SignMinimax.irrational_log_ratio
#print axioms SignMinimax.hadamard_orders_dense_tail
