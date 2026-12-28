import Audit.Fixed

open Finset SemiprimeEgypt
namespace Audit.Data

/-- An exhaustive trial-division test, with any strict upper bound for the square root. -/
def trials (p m : ℕ) : Bool :=
  decide (2 ≤ p) && decide (p < m*m) &&
    (List.range m).all fun i => decide (i < 2 ∨ p % i ≠ 0)

theorem prime_ok {p : ℕ} (m : ℕ) (h : trials p m = true) : p.Prime := by
  simp only [trials, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  refine Nat.prime_def_le_sqrt.mpr ⟨h.1.1, ?_⟩
  intro i hi il
  exact fun hd => (h.2 i (lt_of_le_of_lt il (Nat.sqrt_lt.mpr h.1.2))).resolve_left
    (not_lt.mpr hi) (Nat.dvd_iff_mod_eq_zero.mp hd)

theorem factor {p q d : ℕ} (hp : p.Prime) (hq : q.Prime) (h : p < q ∧ d = p * q) :
    IsSP d := ⟨p,q,hp,hq,h⟩

def Every (l : List ℕ) := ∀ d ∈ l, IsSP d
theorem nil : Every [] := by simp [Every]
theorem put {x : ℕ} {l : List ℕ} (hx : IsSP x) (h : Every l) : Every (x::l) := by
  intro d hd
  rcases List.mem_cons.mp hd with rfl | hd
  · exact hx
  · exact h d hd

def asc : List ℕ → Bool
  | [] | [_] => true
  | a::b::l => decide (a < b) && asc (b::l)

theorem asc_chain {l : List ℕ} (h : asc l = true) : l.IsChain (· < ·) := by
  match l with
  | [] => simp
  | [_] => simp
  | x::y::l =>
    simp only [asc, Bool.and_eq_true, decide_eq_true_eq] at h
    exact List.IsChain.cons_cons h.1 (asc_chain h.2)

theorem asc_nodup {l : List ℕ} (h : asc l = true) : l.Nodup :=
  (asc_chain h).pairwise.imp (fun h => ne_of_lt h)

theorem sum_list (l : List ℕ) (h : l.Nodup) (f : ℕ → ℕ) :
    ∑ x ∈ l.toFinset, f x = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.nodup_cons] at h
    rw [List.toFinset_cons, sum_insert (by simpa using h.1), ih h.2]
    simp

def sig (T : Finset ℕ) : ℕ := ∑ x ∈ T, x*x
def tests (D k s : ℕ) (l : List ℕ) : Bool :=
  asc l && decide (l.length = k) && decide (k ≤ 48) && decide (0 < D) &&
  (l.all (fun d => decide (D%d = 0))) &&
  decide ((l.map (fun d => D/d)).sum = D) &&
  decide ((l.map (fun d => d*d)).sum = s)

theorem exact_sum {T : Finset ℕ} {D : ℕ}
    (hp : ∀ d ∈ T, 0 < d) (hD : 0 < D) (hd : ∀ d ∈ T, D%d = 0) :
    recipSum T = 1 ↔ ∑ d ∈ T, D/d = D := by
  have ne : (D : ℚ) ≠ 0 := by exact_mod_cast hD.ne'
  have eq : recipSum T * D = ((∑ d ∈ T, D/d : ℕ) : ℚ) := by
    rw [recipSum, sum_mul, Nat.cast_sum]
    apply sum_congr rfl
    intro d hm
    have dn : (d : ℚ) ≠ 0 := by exact_mod_cast (hp d hm).ne'
    rw [Nat.cast_div (Nat.dvd_iff_mod_eq_zero.mpr (hd d hm)) dn]
    ring
  rw [← mul_left_inj' ne, eq, one_mul, Nat.cast_inj]

structure Cert where
  k : ℕ
  s : ℕ
  terms : List ℕ
  target : Target terms.toFinset
  count : terms.toFinset.card = k
  signature : sig terms.toFinset = s
  sorted : asc terms = true

def build (D k s : ℕ) (l : List ℕ) (f : Every l) (h : tests D k s l = true) : Cert := by
  simp only [tests, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨ha,hk⟩,h48⟩,hd⟩,hdiv⟩,hs⟩,hsg⟩ := h
  have hn := asc_nodup ha
  have hc := (List.toFinset_card_of_nodup hn).trans hk
  have hf : ∀ d ∈ l.toFinset, IsSP d := fun d hm => f d (List.mem_toFinset.mp hm)
  refine ⟨k,s,l,⟨hf,hc.le.trans h48,?_⟩,hc,?_,ha⟩
  · rw [exact_sum (D := D) (fun d hm => (hf d hm).pos) hd
      (fun d hm => hdiv d (List.mem_toFinset.mp hm)), sum_list l hn]
    exact hs
  · exact (sum_list l hn _).trans hsg

def Cert.graph (c : Cert) := c.terms.toFinset
def select (cs : List Cert) : Finset (Finset ℕ) := (cs.map Cert.graph).toFinset

theorem distinct {cs : List Cert} (h : asc (cs.map Cert.s) = true) :
    (cs.map Cert.graph).Nodup := by
  apply List.Nodup.of_map sig
  rw [List.map_map]
  have e : sig ∘ Cert.graph = Cert.s := funext fun c => c.signature
  rw [e]
  exact asc_nodup h

theorem group_count (cs : List Cert) (h : (cs.map Cert.graph).Nodup) (k : ℕ) :
    #{T ∈ select cs | T.card = k} = (cs.filter fun c => decide (c.k = k)).length := by
  rw [select, List.filter_toFinset, List.toFinset_card_of_nodup (h.filter _), List.filter_map,
      List.length_map]
  congr 2
  funext c
  simp only [Function.comp_apply, show c.graph.card = c.k from c.count]

theorem solutions (cs : List Cert) {T : Finset ℕ} (h : T ∈ select cs) : Target T := by
  obtain ⟨c,_,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
  exact c.target
end Audit.Data
