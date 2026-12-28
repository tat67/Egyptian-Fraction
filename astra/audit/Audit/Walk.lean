import Audit.Prune

open Finset SemiprimeEgypt
namespace Audit
variable {S F : SetN} {t d : ℕ} {a b : Paths}

theorem ExactAt.join (ha : ExactAt S t F a) (hb : ExactAt (insert d S) t F b)
    (hi : Internal t d) (hn : d ∉ F) (hs : d ∉ S) :
    ExactAt S t (insert d F) (a ++ b.map (insert d)) := by
  constructor
  · rw [List.nodup_append]
    refine ⟨ha.raw,List.Nodup.map_on ?_ hb.raw,?_⟩
    · intro V hv W hw he
      have hv' := ((hb.spec V).mp hv).2.no hi hn
      have hw' := ((hb.spec W).mp hw).2.no hi hn
      rw [← erase_insert hv',he,erase_insert hw']
    · intro V hv W hw he
      obtain ⟨U,_,rfl⟩ := List.mem_map.mp hw
      exact ((ha.spec V).mp hv).2.no hi hn (he.symm ▸ mem_insert_self d U)
  · intro W
    rw [List.mem_append,List.mem_map]
    constructor
    · rintro (h|⟨V,h,rfl⟩)
      · obtain ⟨he,hw⟩ := (ha.spec W).mp h
        exact ⟨he,hw.mono (subset_insert _ _)⟩
      · obtain ⟨he,hw⟩ := (hb.spec V).mp h
        exact ⟨he.pull hs,hw.pick d⟩
    · rintro ⟨he,hw⟩
      by_cases hd : d ∈ W
      · right
        have h' := hw.take (d := d)
        rw [erase_insert hn] at h'
        exact ⟨_,(hb.spec _).mpr ⟨he.force hd,h'⟩,insert_erase hd⟩
      · left
        have h' := hw.skip hd
        rw [erase_insert hn] at h'
        exact (ha.spec _).mpr ⟨he,h'⟩

noncomputable def walk (policy : Policy) (t : ℕ) (finish : SetN → Paths) :
    List ℕ → SetN → Paths
  | [], S => finish S
  | d::ds,S => by
    classical
    exact if (policy t (d::ds).toFinset S).ok S then
      walk policy t finish ds S ++ (walk policy t finish ds (insert d S)).map (insert d)
    else []

theorem walk_exact (policy : Policy) {finish : SetN → Paths} (ht : 0 < t)
    (stop : ∀ U, Legal U → Inside U t → Exact U t (finish U))
    {ds : List ℕ} (hd : ds.Nodup) (hi : ∀ d ∈ ds, Internal t d)
    (hl : Legal S) (hs : Inside S t) (hne : ∀ d ∈ ds, d ∉ S) :
    ExactAt S t ds.toFinset (walk policy t finish ds S) := by
  classical
  induction ds generalizing S with
  | nil =>
    rw [walk,List.toFinset_nil]
    exact (stop S hl hs).at_empty
  | cons d ds ih =>
    rw [walk]
    split
    · have hh := hi d List.mem_cons_self
      have hh' := hne d List.mem_cons_self
      have ⟨hn,hn'⟩ := List.nodup_cons.mp hd
      have hm := fun e (h : e ∈ ds) => hi e (List.mem_cons_of_mem _ h)
      have hm' := fun e (h : e ∈ ds) => hne e (List.mem_cons_of_mem _ h)
      have ha := ih hn' hm hl hs hm'
      have hb := ih hn' hm (hl.add hh) (hh.add hs) (fun e he hv =>
        (mem_insert.mp hv).elim (fun h => hn (h ▸ he)) (hm' e he))
      rw [List.toFinset_cons]
      exact ha.join hb hh (by simpa using hn) hh'
    · exact ExactAt.reject ht ‹_›

def Current (q : ℕ) (l : List ℕ) := l.Nodup ∧ ∀ d, d ∈ l ↔ ∃ p ∈ primes q, d = p*q

theorem Current.internal {q : ℕ} {l : List ℕ} (h : Current q l) (hq : q.Prime) :
    ∀ d ∈ l, Internal (q+1) d := by
  intro d hd
  obtain ⟨p,hp,rfl⟩ := (h.2 _).mp hd
  obtain ⟨hp,hl⟩ := mem_primes.mp hp
  exact ⟨p,q,hp,hq,hl,Nat.lt_succ_self _,rfl⟩

theorem current_open {q : ℕ} {l : List ℕ} (h : Current q l) (hq : q.Prime) (hl : Legal S) :
    OpenAt (q+1) l.toFinset S ↔ Beyond S q := by
  constructor
  · intro hw
    apply hw.sealed
    · intro p hp
      exact mem_primes.mpr ⟨(mem_primes.mp hp).1,(mem_primes.mp hp).2.trans (Nat.lt_succ_self _)⟩
    · intro i hi j hj hm
      obtain ⟨p,hp,he⟩ := (h.2 _).mp (List.mem_toFinset.mp hm)
      obtain ⟨hip,hit⟩ := mem_primes.mp hi
      obtain ⟨hjp,hjt⟩ := mem_primes.mp hj
      have hd : q ∣ i*j := by rw [he]; exact dvd_mul_left _ _
      rcases prime_dvd_sp hip hjp hq hd with e|e <;> omega
  · intro hw i j hip hjp hit hjt hm
    apply List.mem_toFinset.mpr
    apply (h.2 _).mpr
    have hne := (hl.nbr hip ((mem_nbr hip.pos).mpr hm)).2
    by_cases hi : i = q
    · subst i
      exact ⟨j,mem_primes.mpr ⟨hjp,by omega⟩,mul_comm _ _⟩
    have hn := hw.low hip hjp (by omega) hm
    exact ⟨i,mem_primes.mpr ⟨hip,by omega⟩,by rw [show j = q by omega]⟩

end Audit
