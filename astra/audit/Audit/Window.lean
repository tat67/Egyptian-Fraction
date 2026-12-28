import Audit.Offer
import Audit.Balancer
open Finset SemiprimeEgypt
namespace Audit.Exec

def strip (q : ℕ) : List Edge := (desc q).map (fun i => (i,q))
def blocks (qs : List ℕ) := qs.flatMap strip
def bank (qs : List ℕ) := covered ∅ (blocks qs)

theorem strip_eq (q : ℕ) : (strip q).map endpoint = column q := by
  rw [strip,List.map_map]; rfl

theorem mem_strip {q : ℕ} {e : Edge} : e ∈ strip q ↔ e.1 ∈ primes q ∧ e.2 = q := by
  obtain ⟨i,j⟩ := e
  simp [strip,eq_comm]

theorem cover_eq (es : List Edge) : covered ∅ es = (es.map endpoint).toFinset := by ext;simp

theorem bank_eq (t : ℕ) : bank (desc t) = (coreOrder t).toFinset := by
  rw [bank,cover_eq,blocks,List.map_flatMap]
  simp_rw [strip_eq]
  rfl

theorem bank_step (q : ℕ) (qs : List ℕ) : bank (q::qs) = covered (bank qs) (strip q) := by
  ext i
  simp only [bank,blocks,List.flatMap_cons,mem_covered,List.map_append,List.mem_append,
    notMem_empty,false_or,or_comm]

structure RangeOK (t : ℕ) (P : SetN) (qs : List ℕ) : Prop where
  total : P ∪ qs.toFinset = primes t
  large : ∀ p ∈ P, ∀ q ∈ qs, q < p
  order : qs.Pairwise (fun i j => j < i)

variable {t i j q : ℕ} {P F : SetN} {qs : List ℕ}

theorem first (t : ℕ) : RangeOK t ∅ (desc t) := by
  refine ⟨by ext;simp,by simp,List.pairwise_reverse.mpr ?_⟩
  exact List.pairwise_lt_range.filter _

theorem RangeOK.mem (h : RangeOK t P qs) (hi : i ∈ qs) : i ∈ primes t := by
  rw [← h.total]
  exact mem_union_right _ (List.mem_toFinset.mpr hi)

theorem RangeOK.low (h : RangeOK t P qs) : P ⊆ primes t := by
  rw [← h.total]
  exact subset_union_left

theorem RangeOK.free (h : RangeOK t P (q::qs)) : q ∉ P :=
  fun hq => (h.large _ hq _ List.mem_cons_self).false

theorem RangeOK.next (h : RangeOK t P (q::qs)) : RangeOK t (insert q P) qs := by
  refine ⟨?_,?_,(List.pairwise_cons.mp h.order).2⟩
  · rw [insert_union,← union_insert,← List.toFinset_cons,h.total]
  · intro p hp j hj
    rcases mem_insert.mp hp with rfl|hp
    · exact (List.pairwise_cons.mp h.order).1 j hj
    exact h.large _ hp j (List.mem_cons_of_mem _ hj)

theorem one_piece (hq : q ∈ primes t) (hn : ∀ i ∈ primes q, i*q ∉ F) :
    Pieces t F (strip q) := by
  obtain ⟨hp,hl⟩ := mem_primes.mp hq
  refine ⟨?_,by rw [strip_eq]; exact (column_ok hp).1,?_⟩
  · rintro ⟨i,j⟩ hm
    obtain ⟨hi,hj⟩ := mem_strip.mp hm
    obtain ⟨h1,h2⟩ := mem_primes.mp hi
    exact ⟨h1,hj.symm ▸ hp,hj.symm ▸ h2,hj.symm ▸ hl⟩
  · rintro ⟨i,j⟩ hm
    obtain ⟨hi,hj⟩ := mem_strip.mp hm
    rw [endpoint,hj]
    exact hn _ hi

theorem RangeOK.all (h : RangeOK t P qs) : Pieces t ∅ (blocks qs) := by
  have shape : ∀ e ∈ blocks qs, GoodEdge t e.1 e.2 := by
    intro e he
    obtain ⟨j,hj,hv⟩ := List.mem_flatMap.mp he
    exact (one_piece (F := ∅) (h.mem hj) (by simp)).shape _ hv
  refine ⟨shape,List.Nodup.map_on ?_ ?_,fun _ _ => notMem_empty _⟩
  · rintro ⟨x,y⟩ hx ⟨i,j⟩ hi he
    have a := shape _ hx
    have b := shape _ hi
    obtain ⟨e1,e2⟩ := ordered_unique a.1 a.2.1 b.1 b.2.1 a.2.2.1 b.2.2.1 he
    exact Prod.ext e1 e2
  · exact apart_flat (h.order.imp (fun h => Ne.symm h.ne))
      (fun j hj => List.Nodup.of_map endpoint (by rw [strip_eq];exact
        (column_ok (mem_primes.mp (h.mem hj)).1).1))
      (fun x _ y _ e h1 h2 => (mem_strip.mp h1).2.symm.trans (mem_strip.mp h2).2)

theorem RangeOK.unused (h : RangeOK t P (q::qs)) (hi : i ∈ primes q) : i*q ∉ bank qs := by
  intro hh
  have hv := (mem_covered.mp hh).resolve_left (notMem_empty _)
  obtain ⟨e,he,he'⟩ := List.mem_map.mp hv
  have he1 := h.next.all.shape e he
  obtain ⟨j,hj,hj'⟩ := List.mem_flatMap.mp he
  have e2 := (mem_strip.mp hj').2
  obtain ⟨hp,hlt⟩ := mem_primes.mp hi
  have hq := (mem_primes.mp (h.mem List.mem_cons_self)).1
  have eq := (ordered_unique he1.1 he1.2.1 hp hq he1.2.2.1 hlt he').2
  exact (List.pairwise_cons.mp h.order).1 j hj |>.ne (e2.symm.trans eq)

theorem RangeOK.window (h : RangeOK t P (q::qs)) : Window t P false (bank qs) (strip q) := by
  have hi := h.mem List.mem_cons_self
  refine ⟨one_piece hi (fun _ hj => h.unused hj),h.low,?_,?_,?_⟩
  · rw [← bank_step]
    intro i hip j hjp hm
    have hv := (mem_covered.mp hm).resolve_left (notMem_empty _)
    obtain ⟨e,he,he'⟩ := List.mem_map.mp hv
    have he1 := h.all.shape e he
    obtain ⟨x,hx,hx'⟩ := List.mem_flatMap.mp he
    have e2 := (mem_strip.mp hx').2
    have hd : e.2 ∣ i*j := by rw [← he',endpoint]; exact dvd_mul_left _ _
    have hip' := (mem_primes.mp (h.low hip)).1
    have hjp' := (mem_primes.mp (h.low hjp)).1
    have h1 := h.large i hip x hx
    have h2 := h.large j hjp x hx
    rcases prime_dvd_sp hip' hjp' he1.2.1 hd with hh|hh <;> omega
  · intro e he
    have hx := (mem_primes.mp (mem_strip.mp he).1).2
    simp only [Bool.false_eq_true,iff_false]
    exact fun hm => (h.large _ hm _ List.mem_cons_self).not_gt hx
  · intro e he
    rw [(mem_strip.mp he).2]
    exact h.free

theorem tail_window (hq : q.Prime) : Window (q+1) (primes q) true ∅ (strip q) := by
  refine ⟨one_piece (mem_primes.mpr ⟨hq,by omega⟩) (by simp),?_,?_,?_,?_⟩
  · intro p hm
    exact mem_primes.mpr ⟨(mem_primes.mp hm).1,Nat.lt_succ_of_lt (mem_primes.mp hm).2⟩
  · rw [cover_eq,strip_eq]
    intro i hi j hj hm
    obtain ⟨r,_,he⟩ := ((column_ok hq).2 _).mp (List.mem_toFinset.mp hm)
    obtain ⟨hip,hit⟩ := mem_primes.mp hi
    obtain ⟨hjp,hjt⟩ := mem_primes.mp hj
    have hd : q ∣ i*j := by rw [he]; exact dvd_mul_left _ _
    rcases prime_dvd_sp hip hjp hq hd with e|e <;> omega
  · intro e he;exact ⟨fun _ => rfl,fun _ => (mem_strip.mp he).1⟩
  · intro e he;rw [(mem_strip.mp he).2];simp

end Audit.Exec
