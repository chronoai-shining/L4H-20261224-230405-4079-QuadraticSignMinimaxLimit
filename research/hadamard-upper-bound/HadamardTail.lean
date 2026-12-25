import HadamardOrders
import HadamardDensity
import Restriction

open Filter Topology

namespace SignMinimax

theorem eventual_half_bound (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, normalizedSignMinimum n ≤ 1/2+ε := by
  let r := Real.sqrt (1+2*ε)
  have hrsq : r^2 = 1+2*ε := Real.sq_sqrt (by linarith)
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr : 1 < r := by
    by_contra! h
    have hh := mul_le_mul h h hr0 (by norm_num : (0 : ℝ) ≤ 1)
    nlinarith only [hh, hrsq, hε]
  obtain ⟨lower,hcover⟩ := hadamard_orders_dense_tail hr
  obtain ⟨N,hN⟩ := exists_nat_ge lower
  filter_upwards [eventually_ge_atTop (max N 1)] with n hn
  have hn1 : 1 ≤ n := (le_max_right N 1).trans hn
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hnL : lower ≤ (n : ℝ) := hN.trans (by exact_mod_cast (le_max_left N 1).trans hn)
  obtain ⟨a,b,hl,hu⟩ := hcover n hnL
  let m := 2^(a+1)*12^b
  have hmcast : (m : ℝ) = (2 : ℝ)^(a+1)*12^b := by dsimp [m]; push_cast; rfl
  rw [← hmcast] at hl hu
  have hnm : n ≤ m := by exact_mod_cast hl
  have hm0 : 0 < (m : ℝ) := hn0.trans_le hl
  have sqrtBound : Real.sqrt m ≤ r * Real.sqrt n := by
    calc
      Real.sqrt m ≤ Real.sqrt (r*n) := Real.sqrt_le_sqrt hu.le
      _ = Real.sqrt r * Real.sqrt n := Real.sqrt_mul hr0 _
      _ ≤ r * Real.sqrt n := by
        have hroot : Real.sqrt r ≤ r := by
          have hroot2 := Real.sq_sqrt hr0
          have hsq : r ≤ r*r := by
            nlinarith only [mul_nonneg (sub_nonneg.mpr hr.le) hr0]
          have hnon := Real.sqrt_nonneg r
          by_contra! h
          nlinarith only [mul_lt_mul_of_pos_left h (lt_trans (by norm_num) hr),
            mul_lt_mul_of_pos_right h (lt_of_le_of_lt hr0 h), hroot2, hsq]
        exact mul_le_mul_of_nonneg_right hroot (Real.sqrt_nonneg _)
  have Dbound : (m : ℝ)*Real.sqrt m ≤ r^2*((n : ℝ)*Real.sqrt n) := by
    calc
      _ ≤ (r*n)*(r*Real.sqrt n) := mul_le_mul hu.le sqrtBound (Real.sqrt_nonneg _)
        (mul_nonneg hr0 hn0.le)
      _ = _ := by ring
  have hnD : 0 < (n : ℝ)*Real.sqrt n := mul_pos hn0 (Real.sqrt_pos.2 hn0)
  have hmD : 0 < (m : ℝ)*Real.sqrt m := mul_pos hm0 (Real.sqrt_pos.2 hm0)
  have hhalf := half_bound_at_dense_orders a b
  change SignLimit.M m / ((m : ℝ)*Real.sqrt m) ≤ 1/2 at hhalf
  have hM := (div_le_iff₀ hmD).mp hhalf
  change SignLimit.M n / ((n : ℝ)*Real.sqrt n) ≤ 1/2+ε
  apply (div_le_iff₀ hnD).mpr
  calc
    _ ≤ SignLimit.M m := SignLimit.mono hnm
    _ ≤ (1/2)*((m : ℝ)*Real.sqrt m) := hM
    _ ≤ (1/2)*(r^2*((n : ℝ)*Real.sqrt n)) := mul_le_mul_of_nonneg_left Dbound (by norm_num)
    _ = _ := by rw [hrsq]; ring

theorem limsup_le_half : Filter.limsup normalizedSignMinimum atTop ≤ (1/2 : ℝ) := by
  have hb : (atTop : Filter ℕ).IsBoundedUnder (fun x y : ℝ => y ≤ x) normalizedSignMinimum := by
    refine ⟨0, Filter.eventually_map.mpr (Filter.Eventually.of_forall (fun n => ?_))⟩
    change 0 ≤ SignLimit.M n / ((n : ℝ)*Real.sqrt n)
    apply div_nonneg ?_ (by positivity)
    exact SignLimit.positive _ (fun _ _ => abs_nonneg _)
  apply le_of_forall_pos_le_add
  intro ε hε
  exact Filter.limsup_le_of_le hb.isCobounded_le (eventual_half_bound ε hε)

end SignMinimax

#print axioms SignMinimax.eventual_half_bound
#print axioms SignMinimax.limsup_le_half
