import Audit.Schedule
open Finset SemiprimeEgypt
namespace Audit.Exec

def CacheOK (c : Array Bool) : Prop := ∀ p : ℕ, testP c p = true ↔ p.Prime

theorem cache_ok (n : ℕ) : CacheOK (primeCache n) := by
  intro p
  rw [testP]
  split <;> simp [primeCache]

variable {c : Array Bool} {t i j q z : ℕ} {l b d : List ℕ} {B : SetN}

theorem CacheOK.up (h : CacheOK c) (t : ℕ) : (upTo c t).toFinset = primes t := by
  ext p
  simp only [upTo,List.mem_toFinset,List.mem_filter,List.mem_range,h p,mem_primes,and_comm]

theorem up_nodup (c : Array Bool) (q : ℕ) : (upTo c q).Nodup :=
  List.nodup_range.filter _

theorem CacheOK.interval (h : CacheOK c) :
    q ∈ between c t z ↔ q.Prime ∧ t ≤ q ∧ q ≤ z := by
  simp only [between,List.mem_filter,List.mem_range',one_mul,h q]
  constructor
  · rintro ⟨⟨u,hu,he⟩,hp⟩
    exact ⟨hp,by omega,by omega⟩
  · rintro ⟨hp,ht,hz⟩
    exact ⟨⟨q-t,by omega,by omega⟩,hp⟩

theorem interval_nodup (c : Array Bool) (t z : ℕ) : (between c t z).Nodup :=
  (List.nodup_range' 1).filter _

theorem subSet (hs : b.Sublist l) : b.toFinset ⊆ l.toFinset :=
  fun _ h => List.mem_toFinset.mpr (hs.subset (List.mem_toFinset.mp h))

theorem realize (hb : B ⊆ l.toFinset) : ∃ b, List.Sublist b l ∧ b.toFinset = B := by
  refine ⟨l.filter (fun i => decide (i ∈ B)),List.filter_sublist,?_⟩
  ext p
  simp only [List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
  exact ⟨And.right,fun hp => ⟨List.mem_toFinset.mp (hb hp),hp⟩⟩

theorem subEq (hl : l.Nodup) (hb : b.Sublist l) (hd : d.Sublist l)
    (he : b.toFinset = d.toFinset) : b = d := by
  induction l generalizing b d with
  | nil => simp_all
  | cons i l ih =>
    obtain ⟨hn,hl⟩ := List.nodup_cons.mp hl
    rcases List.sublist_cons_iff.mp hb with h|⟨b,rfl,h⟩ <;>
      rcases List.sublist_cons_iff.mp hd with k|⟨d,rfl,k⟩
    · exact ih hl h k he
    · exact (hn (h.subset (List.mem_toFinset.mp (he.symm ▸
        (List.mem_toFinset.mpr (List.mem_cons_self : i ∈ i::d)))))).elim
    · exact (hn (k.subset (List.mem_toFinset.mp (he ▸
        (List.mem_toFinset.mpr (List.mem_cons_self : i ∈ i::b)))))).elim
    · congr 1
      apply ih hl h k
      have hi := congrArg (fun F : SetN => F.erase i) he
      simpa only [List.toFinset_cons,
        erase_insert (by simpa using (show i ∉ b from fun h' => hn (h.subset h')) : i ∉ b.toFinset),
        erase_insert (by simpa using (show i ∉ d from fun h' => hn (k.subset h')) : i ∉ d.toFinset)] using hi

@[simp] theorem mem_without : i ∈ without l b ↔ i ∈ l ∧ i ∉ b := by
  simp [without]

@[simp] theorem without_set (l b : List ℕ) :
    (without l b).toFinset = l.toFinset \ b.toFinset := by ext; simp

theorem without_nodup (hl : l.Nodup) (b : List ℕ) :
    (without l b).Nodup := hl.filter _

theorem append_fresh (hl : l.Nodup) (hb : b.Nodup) :
    (l ++ without b l).Nodup := by
  refine List.nodup_append.mpr ⟨hl,without_nodup hb l,?_⟩
  rintro p hp _ hh rfl
  exact (mem_without.mp hh).2 hp

theorem append_set (l b : List ℕ) :
    (l ++ without b l).toFinset = l.toFinset ∪ b.toFinset := by
  rw [List.toFinset_append,without_set]
  ext i
  simp only [mem_union,mem_sdiff]
  tauto

theorem flat_filter {α β : Type} (l : List α) (p : α → Bool) (f : α → List β) :
    (l.filter p).flatMap f = l.flatMap (fun x => if p x then f x else []) := by
  induction l with
  | nil => rfl
  | cons x xs ih => cases h : p x <;> simp [h,ih]

end Audit.Exec
