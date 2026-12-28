import Audit.Sieve
import Audit.Ranges
namespace Audit.Cpp
open Audit.Exec

theorem selected_eq {lo z L : ℕ} (h : z ≤ L) {c : Array Bool} (hc : CacheOK c) :
    ((sieve L).filter (fun q => decide (lo ≤ q ∧ q ≤ z))) = between c lo z := by
  refine ((sorted_sieve L).filter _).eq_of_mem_iff ((List.pairwise_lt_range' 1).filter _) ?_
  intro p
  rw [List.mem_filter,mem_sieve,decide_eq_true_eq,hc.interval]
  exact ⟨fun a => ⟨a.1.1,a.2⟩,fun a => ⟨⟨a.1,a.2.2.trans h⟩,a.2⟩⟩

theorem prefix_eq {t L : ℕ} (h : t ≤ L+1) :
    ((sieve L).filter (fun q => decide (q < t))) = (desc t).reverse := by
  have hs : (desc t).reverse.Pairwise (· < ·) := by
    rw [desc,List.reverse_reverse]
    exact List.pairwise_lt_range.filter _
  apply ((sorted_sieve L).filter _).eq_of_mem_iff hs
  intro p
  rw [List.mem_filter,mem_sieve,decide_eq_true_eq,List.mem_reverse,mem_desc]
  exact ⟨fun a => ⟨a.1.1,a.2⟩,fun a => ⟨⟨a.1,by omega⟩,a.2⟩⟩

def index (t : ℕ) := ((sieve 1000000).filter (fun q => decide (q < t))).length

theorem index_eq {t : ℕ} (h : t ≤ 1000001) : index t = (desc t).length := by
  unfold index
  rw [prefix_eq h,List.length_reverse]

theorem indices : index 79 = 21 ∧ index 83 = 22 ∧ index 503 = 95 := by
  rw [index_eq (by decide : 79 ≤ 1000001),index_eq (by decide : 83 ≤ 1000001),
    index_eq (by decide : 503 ≤ 1000001)]
  exact ⟨prime_dimensions.1,prime_dimensions.2.1,prime_dimensions.2.2.1⟩

set_option maxRecDepth 6000 in
theorem top_prime : Nat.Prime 999983 :=
  Data.prime_ok 1001 (by decide +kernel)

theorem top_limit {x : ℕ} (hx : x.Prime) (hl : x ≤ 1000000) : x ≤ 999983 := by
  by_contra hn
  have hc : (List.range' 999984 17).all (fun p =>
      [2,3,5,17,19,757].any fun d => decide (2 ≤ d ∧ d < p ∧ p % d = 0)) = true := by
    decide +kernel
  simp only [List.all_eq_true,List.mem_range',List.any_eq_true,decide_eq_true_eq] at hc
  obtain ⟨d,_,hd,hd',h⟩ := hc x ⟨x-999984,by omega,by omega⟩
  have := hx.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero h)
  omega

theorem last_of_max {q : ℕ} {s : List ℕ} (hs : s.Pairwise (· < ·))
    (hm : q ∈ s) (hu : ∀ p ∈ s, p ≤ q) : s.getLast? = some q := by
  obtain ⟨l,r,rfl⟩ := List.mem_iff_append.mp hm
  cases r with
  | nil => exact List.getLast?_eq_some_iff.mpr ⟨l,rfl⟩
  | cons b bs =>
    have h := (List.pairwise_cons.mp (List.pairwise_append.mp hs).2.1).1 b List.mem_cons_self
    exact False.elim ((not_lt_of_ge (hu b (by simp))) h)

theorem last_prime : (sieve 1000000).getLast? = some 999983 :=
  last_of_max (sorted_sieve _) (mem_sieve.mpr ⟨top_prime,by decide⟩)
    (fun _ hm => (mem_sieve.mp hm).elim top_limit)

theorem guard_complete {z lo : ℕ} (h : z < 999983) :
    ((sieve 1000000).filter (fun q => decide (lo ≤ q ∧ q ≤ z))) =
      between (primeCache 1000001) lo z :=
  selected_eq (by omega) (cache_ok _)

theorem sieve_bounds {x y : ℕ} (hx : 2 ≤ x) (hg : x ≤ 1000000/x) (hy : y ≤ 1000000) :
    x*x ≤ 1000000 ∧ y+x ≤ 1001000 ∧ fits 32 (y+x) := by
  have h := (Nat.le_div_iff_mul_le (by omega : 0 < x)).mp hg
  have h' := Nat.le_sqrt.mpr h
  rw [show Nat.sqrt 1000000 = 1000 by decide +kernel] at h'
  unfold fits
  omega

end Audit.Cpp
